/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncompleteMarkets.SavingsGrid
import LSIncompleteMarkets.EaCurve
import IncompleteMarkets.BWExamples
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exercises 18.1–18.7

Ljungqvist and Sargent (LS), Chapter 18, Exercises, pp. 827–835. The analytic parts:

* **18.1** (random discount factor): the three coupled Bellman equations
  `v(β̄ᵢ, a, s) = max {u(c) + β̄ᵢ ∑ⱼ∑_{s′} Pᵢⱼ P(s, s′)v(β̄ⱼ, a′, s′)}` on a grid
  (`ex181Bellman`); they have a unique solution and value iteration converges, because the
  operator contracts with modulus `max β̄ᵢ < 1` (`exercise_18_1_a`, `exercise_18_1_b`).
* **18.2(a)** (Bertola's mobility costs): the Bellman equation with the move/stay choice
  (`ex182Bellman`, `exercise_18_2_a`); in a good job, moving is strictly dominated
  (`exercise_18_2_a_good`). Parts (b)–(d) are Matlab computations.
* **18.3** (unemployment): the employed value in closed form and the reservation-wage property
  (`exercise_18_3_a`), the difference equation and the stationary condition
  `λ(1 − U) = f(U)[1 − F(w̄)]U` (`exercise_18_3_b`, `exercise_18_3_b_unit`), the stationary
  equilibrium (`Ex183Eqm`, with the degenerate equilibrium `U = 1` forced by `f(1) = 0`,
  `exercise_18_3_c`).
* **18.4** (asset insurance): the Bellman equation including the income `y` (`ex184Bellman`,
  `exercise_18_4_bellman`; the printed equation drops `y`, `exercise_18_4_printed`), the
  identity `ν = Y + τ` for a balanced insurance budget (`exercise_18_4_budget`) and the
  stationary equilibrium (`Ex184Eqm`, `exercise_18_4_example`).
* **18.5** (Acemoglu–Shimer): the four coupled Bellman equations (`ex185Bellman`,
  `exercise_18_5_a`) with the upgrade probability of part (c) (`exercise_18_5_c`, reducing to
  part (a) at `δ_upgrade = 0`), and the stationary equilibrium (`Ex185Eqm`, `exercise_18_5_b`).
* **18.6** (gluing equilibria): (a) Huggett's equilibrium (Miao's `BWHuggettEqm`); (b) `F` is
  the CDF of the asset marginal of `Λ` (`exercise_18_6_b`); (e) a Bewley equilibrium with valued
  fiat money (`exercise_18_6_e`); (f) the inverse probability integral transform: `G⁻¹(i)`, `i`
  uniform on `(0, 1)`, has CDF `G` (`exercise_18_6_f_quantile`), the transfer
  `T̃ = G⁻¹ − F⁻¹` moves the distribution from `F` to `G` preserving ranks (`exercise_18_6_f`);
  with the printed `a_B = (1 + r₀)a_H + T̃` it fails (`exercise_18_6_f_printed_false`), and the
  transfer `T̃ = G⁻¹ − (1 + r₀)F⁻¹` repairs it (`exercise_18_6_f_corrected`).
* **18.7** (real bills): (a) `A_{t+1} = (M_{t+1} − M₀)/p`, (b) market clearing at the original
  price level for every purchase sequence, (c) `p = M₀/Ea(0)` rises with `M₀` and does not
  depend on `M_t`, `t ≥ 1` (`exercise_18_7_a`, `exercise_18_7_b`, `exercise_18_7_c`).
-/

namespace LS.IncompleteMarkets

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology
open Miao.IncompleteMarkets

/-! ### Exercise 18.1 -/

/-- The data of Exercise 18.1: an asset grid `A`, the discount-factor values `β̄ᵢ` with the
`k`-state chain `Pβ`, employment values `s̄` with the chain `P`. -/
structure Ex181 (n k m : ℕ) where
  A : Fin n → ℝ
  βbar : Fin k → ℝ
  Pβ : Matrix (Fin k) (Fin k) ℝ
  sbar : Fin m → ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  u : ℝ → ℝ
  w : ℝ
  r : ℝ

namespace Ex181

variable {n k m : ℕ}

/-- Feasible asset choices (nonnegative consumption). The state is `(a, (βᵢ, s))`. -/
noncomputable def feas (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) : Finset (Fin n) :=
  {a' | D.A a' ≤ (1 + D.r) * D.A x.1 + D.w * D.sbar x.2.2}

/-- The return `u((1 + r)a + ws − a′)`. -/
noncomputable def ret (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) (a' : Fin n) : ℝ :=
  D.u ((1 + D.r) * D.A x.1 + D.w * D.sbar x.2.2 - D.A a')

/-- The discounted transition weights `1[h′ = a′] β̄ᵢ Pβ(i, j) P(s, s′)`. -/
noncomputable def kern (D : Ex181 n k m) (x : Fin n × (Fin k × Fin m)) (a' : Fin n)
    (y : Fin n × (Fin k × Fin m)) : ℝ :=
  if y.1 = a' then D.βbar x.2.1 * (D.Pβ x.2.1 y.2.1 * D.P x.2.2 y.2.2) else 0

end Ex181

/-- The Bellman operator of Exercise 18.1: for each value `β̄ᵢ` of the discount factor one
Bellman equation, the `k` (= three) equations coupled through `Pβ`. -/
noncomputable def ex181Bellman {n k m : ℕ} (D : Ex181 n k m)
    (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × (Fin k × Fin m) → ℝ) → Fin n × (Fin k × Fin m) → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- The product chain of `(β, s)` has rows summing to one. -/
theorem ex181_prod_rowsum {k m : ℕ} {Pβ : Matrix (Fin k) (Fin k) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hPβ : sgStochastic Pβ) (hP : sgStochastic P)
    (i : Fin k) (s : Fin m) : ∑ y : Fin k × Fin m, Pβ i y.1 * P s y.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hP.2, mul_one, hPβ.2]

/-- **LS, Exercise 18.1, p. 827**: if `0 ≤ β̄ᵢ ≤ β̄ < 1`, `Pβ`, `P` are stochastic and some grid
point is affordable in every state, the coupled Bellman equations have a unique solution. -/
theorem exercise_18_1_a {n k m : ℕ} (D : Ex181 n k m) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hPβ : sgStochastic D.Pβ) (hP : sgStochastic D.P) {βmax : ℝ}
    (hb0 : 0 ≤ βmax) (hβ0 : ∀ i, 0 ≤ D.βbar i) (hβ : ∀ i, D.βbar i ≤ βmax) (hβ1 : βmax < 1) :
    ∃! v, ex181Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hb0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg (q := fun y : Fin k × Fin m => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2)
      (hβ0 _) (fun y => mul_nonneg (hPβ.1 _ _) (hP.1 _ _)) y
  · have h := fb_grid_kern_mass (S := Fin k × Fin m) a (D.βbar x.2.1)
      fun y => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2
    simp only [Ex181.kern]
    rw [h, ex181_prod_rowsum hPβ hP, mul_one]
    exact hβ _

/-- **LS, Exercise 18.1, p. 828 (the algorithm)**: iterating on the coupled Bellman equations
from any initial guess converges to their solution (value iteration). -/
theorem exercise_18_1_b {n k m : ℕ} (D : Ex181 n k m) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hPβ : sgStochastic D.Pβ) (hP : sgStochastic D.P) {βmax : ℝ}
    (hb0 : 0 ≤ βmax) (hβ0 : ∀ i, 0 ≤ D.βbar i) (hβ : ∀ i, D.βbar i ≤ βmax) (hβ1 : βmax < 1)
    (v₀ : Fin n × (Fin k × Fin m) → ℝ) :
    ∃ v, ex181Bellman D hfeas v = v ∧
      Tendsto (fun j => (ex181Bellman D hfeas)^[j] v₀) atTop (𝓝 v) := by
  refine fb_value_iteration D.feas hfeas D.ret D.kern (fun x a y => ?_) hb0 hβ1 (fun x a => ?_) v₀
  · exact fb_grid_kern_nonneg (q := fun y : Fin k × Fin m => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2)
      (hβ0 _) (fun y => mul_nonneg (hPβ.1 _ _) (hP.1 _ _)) y
  · have h := fb_grid_kern_mass (S := Fin k × Fin m) a (D.βbar x.2.1)
      fun y => D.Pβ x.2.1 y.1 * D.P x.2.2 y.2
    simp only [Ex181.kern]
    rw [h, ex181_prod_rowsum hPβ hP, mul_one]
    exact hβ _

/-! ### Exercise 18.2 -/

/-- The data of Exercise 18.2 (Bertola): an asset grid `A ≥ 0`, gross return `R`, wages
`w_g > w_b`, persistence `p`, moving cost `m`. Wage state `0` is the good wage, `1` the bad. -/
structure Ex182 (n : ℕ) where
  A : Fin n → ℝ
  R : ℝ
  wg : ℝ
  wb : ℝ
  p : ℝ
  mc : ℝ
  β : ℝ
  u : ℝ → ℝ

namespace Ex182

variable {n : ℕ}

/-- The wage in state `ω` (`0` good, `1` bad). -/
def wage (D : Ex182 n) (ω : Fin 2) : ℝ := if ω = 0 then D.wg else D.wb

/-- Income given the move decision: a mover pays `m` and starts a new job paying `w_g`. -/
def income (D : Ex182 n) (ω : Fin 2) (move : Bool) : ℝ :=
  if move then D.wg - D.mc else D.wage ω

/-- The wage state from which next period's wage is drawn: a mover's new job is a good job. -/
def source (ω : Fin 2) (move : Bool) : Fin 2 := if move then 0 else ω

/-- The wage transition `Prob(ω′ | ω) = p` if `ω′ = ω`, `1 − p` otherwise. -/
def trans (D : Ex182 n) (ω ω' : Fin 2) : ℝ := if ω' = ω then D.p else 1 - D.p

/-- Feasible choices `(move, A′)` with `c = RA + income − A′ ≥ 0`. -/
noncomputable def feas (D : Ex182 n) (x : Fin n × Fin 2) : Finset (Bool × Fin n) :=
  {a | D.A a.2 ≤ D.R * D.A x.1 + D.income x.2 a.1}

/-- The return `u(RA + income − A′)`. -/
noncomputable def ret (D : Ex182 n) (x : Fin n × Fin 2) (a : Bool × Fin n) : ℝ :=
  D.u (D.R * D.A x.1 + D.income x.2 a.1 - D.A a.2)

/-- Transition weights `β 1[A″ = A′] Prob(ω′ | source)`. -/
noncomputable def kern (D : Ex182 n) (x : Fin n × Fin 2) (a : Bool × Fin n)
    (y : Fin n × Fin 2) : ℝ :=
  if y.1 = a.2 then D.β * D.trans (source x.2 a.1) y.2 else 0

end Ex182

/-- **LS, Exercise 18.2(a), p. 828**: the worker's Bellman equation
`v(A, w) = max_{I ∈ {0, 1}, A′ ≥ 0} {u(RA + w_I − mI − A′) + β E[v(A′, w′) | w_I]}`, where a mover
(`I = 1`) earns `w_g − m` and draws next period's wage from the good state. -/
noncomputable def ex182Bellman {n : ℕ} (D : Ex182 n) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 2 → ℝ) → Fin n × Fin 2 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.2(a)**: with `0 ≤ β < 1`, `0 ≤ p ≤ 1` and a feasible choice in every
state, the worker's Bellman equation has a unique solution, attained by a decision rule
(`fb_attained`), and value iteration converges to it (`fb_value_iteration`). -/
theorem exercise_18_2_a {n : ℕ} (D : Ex182 n) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) (hp0 : 0 ≤ D.p) (hp1 : D.p ≤ 1) :
    ∃! v, ex182Bellman D hfeas v = v := by
  have hq : ∀ ω j, 0 ≤ D.trans ω j := fun ω j => by
    simp only [Ex182.trans]; split_ifs <;> linarith
  have hsum : ∀ ω, ∑ j, D.trans ω j = 1 := fun ω => by
    simp only [Ex182.trans, Fin.sum_univ_two]
    fin_cases ω <;> simp
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (hq _) y
  · simp only [Ex182.kern]
    rw [fb_grid_kern_mass, hsum, mul_one]

/-- **LS, Exercise 18.2(a)**: in a good job moving is strictly dominated. For `u` strictly
increasing and any continuation `v`, at `w = w_g` the objective of moving with `A′` is strictly
below that of staying with the same `A′`: the mover pays `m` for the wage he already has. -/
theorem exercise_18_2_a_good {n : ℕ} (D : Ex182 n) (hu : StrictMono D.u) (hm : 0 < D.mc)
    (v : Fin n × Fin 2 → ℝ) (A : Fin n) (A' : Fin n) :
    D.ret (A, 0) (true, A') + ∑ y, D.kern (A, 0) (true, A') y * v y <
      D.ret (A, 0) (false, A') + ∑ y, D.kern (A, 0) (false, A') y * v y := by
  have hk : ∀ y, D.kern (A, 0) (true, A') y = D.kern (A, 0) (false, A') y := fun y => by
    simp [Ex182.kern, Ex182.source]
  simp only [hk]
  have : D.ret (A, 0) (true, A') < D.ret (A, 0) (false, A') := by
    simp only [Ex182.ret, Ex182.income, Ex182.wage]
    apply hu
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linarith
  linarith

/-! ### Exercise 18.3 -/

/-- **LS, Exercise 18.3(a), p. 829**: the Bellman equation of an employed worker,
`V_e(w) = w + β[(1 − λ)V_e(w) + λV_u]`, gives `V_e(w) = (w + βλV_u)/(1 − β(1 − λ))`. -/
theorem exercise_18_3_a_ve {β lam Vu Ve w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam)
    (h : Ve = w + β * ((1 - lam) * Ve + lam * Vu)) :
    Ve = (w + β * lam * Vu) / (1 - β * (1 - lam)) := by
  have hd : 0 < 1 - β * (1 - lam) := by nlinarith
  rw [eq_div_iff hd.ne']
  linarith

/-- **LS, Exercise 18.3(a)**: the **reservation-wage property**. With `V_e` as above, accepting
(`V_e(w) ≥ V_u`) is optimal iff `w ≥ w̄ = (1 − β)V_u`. -/
theorem exercise_18_3_a {β lam Vu w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) :
    Vu ≤ (w + β * lam * Vu) / (1 - β * (1 - lam)) ↔ (1 - β) * Vu ≤ w := by
  have hd : 0 < 1 - β * (1 - lam) := by nlinarith
  rw [le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- LS, Exercise 18.3(b): the law of motion of the unemployment rate,
`U_{t+1} = U_t + λ(1 − U_t) − f(U_t)[1 − F(w̄)]U_t`. -/
def ex183Next (lam : ℝ) (f : ℝ → ℝ) (Fbar U : ℝ) : ℝ := U + lam * (1 - U) - f U * (1 - Fbar) * U

/-- **LS, Exercise 18.3(b), p. 829**: `U` is a stationary point of the difference equation iff
`λ(1 − U) = f(U)[1 − F(w̄)]U`. -/
theorem exercise_18_3_b (lam : ℝ) (f : ℝ → ℝ) (Fbar U : ℝ) :
    ex183Next lam f Fbar U = U ↔ lam * (1 - U) = f U * (1 - Fbar) * U := by
  simp only [ex183Next]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 18.3(b): with `λ, f(U), F(w̄) ∈ [0, 1]` the difference equation maps `[0, 1]`
into itself. -/
theorem exercise_18_3_b_unit {lam : ℝ} {f : ℝ → ℝ} {Fbar U : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hf0 : 0 ≤ f U) (hf1 : f U ≤ 1) (hF0 : 0 ≤ Fbar) (hF1 : Fbar ≤ 1) (hU0 : 0 ≤ U)
    (hU1 : U ≤ 1) : 0 ≤ ex183Next lam f Fbar U ∧ ex183Next lam f Fbar U ≤ 1 := by
  simp only [ex183Next]
  have h1 : 0 ≤ f U * (1 - Fbar) := mul_nonneg hf0 (by linarith)
  have h2 : f U * (1 - Fbar) ≤ 1 := by nlinarith
  constructor <;> nlinarith [mul_nonneg h1 hU0, mul_nonneg hl0 (sub_nonneg.2 hU1)]

/-- The unemployed worker's Bellman equation with a finite offer distribution (wages `wv j`
with probabilities `q j`), offer probability `μ`, and `V_e(w) = (w + βλV_u)/(1 − β(1 − λ))`:
`V_u = β[μ ∑ⱼ qⱼ max(V_e(wⱼ), V_u) + (1 − μ)V_u]`. -/
def ex183Vu {J : ℕ} (β lam mu : ℝ) (q wv : Fin J → ℝ) (Vu : ℝ) : Prop :=
  Vu = β * (mu * ∑ j, q j * max ((wv j + β * lam * Vu) / (1 - β * (1 - lam))) Vu +
    (1 - mu) * Vu)

/-- **LS, Exercise 18.3(c), p. 829**: a **stationary equilibrium**: an unemployment rate
`U ∈ [0, 1]`, the value `V_u` of the unemployed with offer probability `μ = f(U)`, the
reservation wage `w̄ = (1 − β)V_u`, and the stationary condition with
`F(w̄) = ∑_{wⱼ < w̄} qⱼ`. -/
structure Ex183Eqm {J : ℕ} (β lam : ℝ) (f : ℝ → ℝ) (q wv : Fin J → ℝ) where
  U : ℝ
  Vu : ℝ
  wbar : ℝ
  U_mem : U ∈ Set.Icc (0 : ℝ) 1
  value : ex183Vu β lam (f U) q wv Vu
  reservation : wbar = (1 - β) * Vu
  stationary : lam * (1 - U) = f U * (1 - ∑ j ∈ ({j | wv j < wbar} : Finset (Fin J)), q j) * U

/-- **LS, Exercise 18.3(c)**: since `f(1) = 0`, `U = 1` (no offers, everyone unemployed, `V_u = 0`,
`w̄ = 0`) is always a stationary equilibrium: the stationary condition has the degenerate root
`U = 1` besides any interior one. -/
theorem exercise_18_3_c {J : ℕ} (β lam : ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) (q wv : Fin J → ℝ) :
    ∃ E : Ex183Eqm β lam f q wv, E.U = 1 := by
  refine ⟨⟨1, 0, 0, ⟨zero_le_one, le_rfl⟩, ?_, by ring, ?_⟩, rfl⟩
  · simp [ex183Vu, hf1]
  · simp [hf1]

/-! ### Exercise 18.4 -/

/-- The data of Exercise 18.4: capital grid `K ≥ 0`, income `y`, curvature `α`, tax `τ`,
insurance `g`, returns `x̄₀ > 1 > x̄₁` (state `0` good, `1` bad) with chain `P`. -/
structure Ex184 (n : ℕ) where
  K : Fin n → ℝ
  y : ℝ
  α : ℝ
  τ : ℝ
  g : ℝ
  xbar : Fin 2 → ℝ
  P : Matrix (Fin 2) (Fin 2) ℝ
  β : ℝ
  u : ℝ → ℝ

namespace Ex184

variable {n : ℕ}

/-- Resources `y + max(x, g)k^α − τ`. -/
noncomputable def res (D : Ex184 n) (x : Fin n × Fin 2) : ℝ :=
  D.y + max (D.xbar x.2) D.g * D.K x.1 ^ D.α - D.τ

/-- Feasible `k′` with `c ≥ 0`. -/
noncomputable def feas (D : Ex184 n) (x : Fin n × Fin 2) : Finset (Fin n) :=
  {a | D.K a ≤ D.res x}

/-- The return `u(y + max(x, g)k^α − k′ − τ)`. -/
noncomputable def ret (D : Ex184 n) (x : Fin n × Fin 2) (a : Fin n) : ℝ :=
  D.u (D.res x - D.K a)

/-- Transition weights `β 1[k″ = k′] P(x, x′)`. -/
noncomputable def kern (D : Ex184 n) (x : Fin n × Fin 2) (a : Fin n) (y : Fin n × Fin 2) : ℝ :=
  if y.1 = a then D.β * D.P x.2 y.2 else 0

/-- Average output `Y = ∑ x k^α λ(k, x)`. -/
noncomputable def output (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  ∑ z, D.xbar z.2 * D.K z.1 ^ D.α * lam z

/-- The average return including insurance, `ν = x̄₀∑k^αλ(k, x₀) + max(g, x̄₁)∑k^αλ(k, x₁)`. -/
noncomputable def nu (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  D.xbar 0 * ∑ k, D.K k ^ D.α * lam (k, 0) + max D.g (D.xbar 1) * ∑ k, D.K k ^ D.α * lam (k, 1)

/-- The government's insurance payments `max(0, g − x̄₁)∑k^αλ(k, x₁)`. -/
noncomputable def payout (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) : ℝ :=
  max 0 (D.g - D.xbar 1) * ∑ k, D.K k ^ D.α * lam (k, 1)

end Ex184

/-- **LS, Exercise 18.4, p. 830, corrected**: the household's Bellman operator
`v(k, x) = max_{k′} {u(y + max(x, g)k^α − k′ − τ) + β∑_{x′} v(k′, x′)P(x, x′)}`, including the
income `y` of the budget constraint (which the printed equation omits). -/
noncomputable def ex184Bellman {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 2 → ℝ) → Fin n × Fin 2 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.4**: the (corrected) Bellman equation has a unique solution. -/
theorem exercise_18_4_bellman {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hP : sgStochastic D.P) (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) :
    ∃! v, ex184Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (hP.1 _) y
  · simp only [Ex184.kern]
    rw [fb_grid_kern_mass, hP.2, mul_one]

/-- **Correction to LS, Exercise 18.4, p. 830**: the printed Bellman equation's return
`u(max(x, g)k^α − k′ − τ)` is the return of the budget constraint
`c + k′ + τ ≤ y + max(x, g)k^α` only when `y = 0`; for `y > 0` and `u` strictly increasing it is
strictly smaller at every `(k, x, k′)`. -/
theorem exercise_18_4_printed {n : ℕ} (D : Ex184 n) (hu : StrictMono D.u) (hy : 0 < D.y)
    (x : Fin n × Fin 2) (a : Fin n) :
    D.u (max (D.xbar x.2) D.g * D.K x.1 ^ D.α - D.K a - D.τ) < D.ret x a := by
  apply hu
  simp only [Ex184.res]
  linarith

/-- **LS, Exercise 18.4**: the average return including insurance exceeds average output by the
insurance payments, `ν = Y + max(0, g − x̄₁)∑k^αλ(k, x₁)`; so with the government budget
balanced (`τ` equal to the payments, per household) `ν = Y + τ`. -/
theorem exercise_18_4_budget {n : ℕ} (D : Ex184 n) (lam : Fin n × Fin 2 → ℝ) :
    D.nu lam = D.output lam + D.payout lam := by
  have hmax : max D.g (D.xbar 1) = D.xbar 1 + max 0 (D.g - D.xbar 1) := by
    rcases le_total D.g (D.xbar 1) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  simp only [Ex184.nu, Ex184.output, Ex184.payout, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hmax]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **LS, Exercise 18.4: a stationary equilibrium** for given policy `(τ, g)`: a value function
solving the Bellman equation, a decision rule `k′ = G(k, x)` attaining it, a stationary
distribution `λ(k, x)` of `[G, P]`, and a balanced budget `τ = max(0, g − x̄₁)∑k^αλ(k, x₁)`. -/
structure Ex184Eqm {n : ℕ} (D : Ex184 n) (hfeas : ∀ x, (D.feas x).Nonempty) where
  v : Fin n × Fin 2 → ℝ
  G : Fin n → Fin 2 → Fin n
  lam : Fin n × Fin 2 → ℝ
  bellman : ex184Bellman D hfeas v = v
  feasible : ∀ x, G x.1 x.2 ∈ D.feas x
  attains : ∀ x, v x = D.ret x (G x.1 x.2) + ∑ y, D.kern x (G x.1 x.2) y * v y
  prob : sgProb lam
  stationary : lam ᵥ* sgChain G D.P = lam
  budget : D.τ = D.payout lam

/-- The one-point capital grid `{0}` economy used as an instance. -/
noncomputable def ex184OnePoint (y α g β : ℝ) (u : ℝ → ℝ) : Ex184 1 where
  K := fun _ => 0
  y := y
  α := α
  τ := 0
  g := g
  xbar := ![2, 1 / 2]
  P := fun _ _ => 1 / 2
  β := β
  u := u

theorem ex184_onePoint_feas {y α g β : ℝ} {u : ℝ → ℝ} (hα : 0 < α) (hy : 0 ≤ y) :
    ∀ x, ((ex184OnePoint y α g β u).feas x).Nonempty := fun x => ⟨0, by
  simp only [Ex184.feas, Ex184.res, ex184OnePoint, Finset.mem_filter, Finset.mem_univ,
    true_and, Real.zero_rpow hα.ne', mul_zero]
  linarith⟩

/-- **LS, Exercise 18.4: the definition is not vacuous**: with the capital grid `{0}` (so output
and insurance payments vanish), `τ = 0`, i.i.d. returns `P(x, x′) = 1/2`, the uniform `λ` is a
stationary equilibrium. -/
theorem exercise_18_4_example {y α g β : ℝ} {u : ℝ → ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (Ex184Eqm (ex184OnePoint y α g β u) (ex184_onePoint_feas hα hy)) := by
  set D := ex184OnePoint y α g β u
  have hP : sgStochastic D.P := ⟨fun _ _ => by norm_num [D, ex184OnePoint], fun _ => by
    simp only [D, ex184OnePoint, Fin.sum_univ_two]; norm_num⟩
  obtain ⟨v, hv, -⟩ := exercise_18_4_bellman D (ex184_onePoint_feas hα hy) hP hβ0 hβ1
  have hmem : ∀ x, (0 : Fin 1) ∈ D.feas x := fun x => by
    simp only [D, Ex184.feas, Ex184.res, ex184OnePoint, Finset.mem_filter, Finset.mem_univ,
      true_and, Real.zero_rpow hα.ne', mul_zero]
    linarith
  have hfs : ∀ x, D.feas x = {0} := fun x => by
    ext a; rw [Fin.fin_one_eq_zero a, Finset.mem_singleton]; exact iff_of_true (hmem x) rfl
  refine ⟨⟨v, fun _ _ => 0, fun _ => 1 / 2, hv, fun x => hmem x, fun x => ?_,
    ⟨fun _ => by norm_num, by simp⟩, ?_, ?_⟩⟩
  · have hx := congrFun hv x
    simp only [ex184Bellman, fbBellman, hfs, Finset.sup'_singleton] at hx
    exact hx.symm
  · funext z
    simp only [vecMul, dotProduct, sgChain, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.fin_one_eq_zero z.1, ite_true, ex184OnePoint, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num
  · simp [ex184OnePoint, Ex184.payout, Real.zero_rpow hα.ne']

/-! ### Exercise 18.5 -/

/-- The data of Exercise 18.5 (Acemoglu–Shimer): asset grid `A ≥ 0`, the grid `hv` of hours /
search time, gross return `R`, wages `w_g > w_b`, benefits `b`, tax `τ`, separation rates `δ_g`,
`δ_b`, the upgrade probability `δ_up` of part (c) (`0` in part (a)), the expiry probability `φ`,
arrival rates `m_g < m_b`, and the period utility `U(c, h) = (c(h̄ − h)^η)^{1−θ}/(1 − θ)`.
Employment states: `0` good job, `1` bad job, `2` unemployed and eligible, `3` unemployed and
ineligible. An action is `(a′, h, target, quit)`. -/
structure Ex185 (n q : ℕ) where
  A : Fin n → ℝ
  hv : Fin q → ℝ
  R : ℝ
  β : ℝ
  wg : ℝ
  wb : ℝ
  b : ℝ
  τ : ℝ
  δg : ℝ
  δb : ℝ
  δup : ℝ
  φ : ℝ
  mg : ℝ
  mb : ℝ
  U : ℝ → ℝ → ℝ

namespace Ex185

variable {n q : ℕ}

/-- An action: next assets, hours (or search time), search target (`0` good, `1` bad), quit. -/
abbrev Act (n q : ℕ) := Fin n × Fin q × Fin 2 × Bool

/-- Income: after-tax earnings in a job (zero after quitting), benefits `b` when eligible. -/
def income (D : Ex185 n q) (s : Fin 4) (a : Act n q) : ℝ :=
  if s = 0 then D.wg * D.hv a.2.1 * (1 - D.τ)
  else if s = 1 then (if a.2.2.2 then 0 else D.wb * D.hv a.2.1 * (1 - D.τ))
  else if s = 2 then D.b else 0

/-- Pre-tax earnings (the tax base). -/
def earnings (D : Ex185 n q) (s : Fin 4) (a : Act n q) : ℝ :=
  if s = 0 then D.wg * D.hv a.2.1
  else if s = 1 then (if a.2.2.2 then 0 else D.wb * D.hv a.2.1) else 0

/-- The arrival probability `m_j h` of a job of the targeted type. -/
def arrival (D : Ex185 n q) (a : Act n q) : ℝ := (if a.2.2.1 = 0 then D.mg else D.mb) * D.hv a.2.1

/-- The probability vector of finding the targeted job. -/
def jobVec (t : Fin 2) (f : ℝ) : Fin 4 → ℝ := if t = 0 then ![f, 0, 0, 0] else ![0, f, 0, 0]

/-- The transition of the employment state: a good job ends with probability `δ_g`; a bad job
(not quit) ends with probability `δ_b` and is upgraded with probability `δ_up`; the unemployed
find the targeted job with probability `m_j h`, and eligibility expires with probability `φ`; a
worker who quits searches as an ineligible worker. -/
noncomputable def trans (D : Ex185 n q) (s : Fin 4) (a : Act n q) : Fin 4 → ℝ :=
  if s = 0 then ![1 - D.δg, 0, D.δg, 0]
  else if s = 1 ∧ a.2.2.2 = false then
    ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0]
  else if s = 2 then
    jobVec a.2.2.1 (D.arrival a) + ![0, 0, (1 - D.arrival a) * (1 - D.φ),
      (1 - D.arrival a) * D.φ]
  else jobVec a.2.2.1 (D.arrival a) + ![0, 0, 0, 1 - D.arrival a]

/-- Feasible actions: `a′ = R(a + y − c) ≥ 0` with `c ≥ 0`. -/
noncomputable def feas (D : Ex185 n q) (x : Fin n × Fin 4) : Finset (Act n q) :=
  {a | D.A a.1 / D.R ≤ D.A x.1 + D.income x.2 a}

/-- The return `U(a + y − a′/R, h)`. -/
noncomputable def ret (D : Ex185 n q) (x : Fin n × Fin 4) (a : Act n q) : ℝ :=
  D.U (D.A x.1 + D.income x.2 a - D.A a.1 / D.R) (D.hv a.2.1)

/-- Transition weights `β 1[a″ = a′] Prob(s′ | s, action)`. -/
noncomputable def kern (D : Ex185 n q) (x : Fin n × Fin 4) (a : Act n q)
    (y : Fin n × Fin 4) : ℝ :=
  if y.1 = a.1 then D.β * D.trans x.2 a y.2 else 0

/-- The probabilities are in `[0, 1]`. -/
def Valid (D : Ex185 n q) : Prop :=
  D.δg ∈ Set.Icc (0 : ℝ) 1 ∧ D.δb ∈ Set.Icc (0 : ℝ) 1 ∧ D.δup ∈ Set.Icc (0 : ℝ) 1 ∧
    D.φ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a : Act n q, D.arrival a ∈ Set.Icc (0 : ℝ) 1

end Ex185

theorem ex185_trans_sum {n q : ℕ} (D : Ex185 n q) (s : Fin 4) (a : Ex185.Act n q) :
    ∑ j, D.trans s a j = 1 := by
  simp only [Ex185.trans, Ex185.jobVec]
  split_ifs <;> simp [Fin.sum_univ_four] <;> ring

theorem ex185_trans_nonneg {n q : ℕ} {D : Ex185 n q} (hD : D.Valid) (s : Fin 4)
    (a : Ex185.Act n q) (j : Fin 4) : 0 ≤ D.trans s a j := by
  obtain ⟨⟨hg0, hg1⟩, ⟨hb0, hb1⟩, ⟨hu0, hu1⟩, ⟨hφ0, hφ1⟩, hf⟩ := hD
  obtain ⟨hf0, hf1⟩ := hf a
  simp only [Ex185.trans, Ex185.jobVec]
  fin_cases j <;> split_ifs <;>
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
      add_zero, zero_add] <;>
    positivity

/-- **LS, Exercise 18.5(a), p. 831**: the four coupled Bellman equations, one per employment
state `V_g, V_b, V_u^e, V_u^i`, as a single operator on `(a, state)`: in a good job the worker
chooses hours and savings; in a bad job also whether to quit; unemployed workers choose search
time and the type of job to search for. -/
noncomputable def ex185Bellman {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty) :
    (Fin n × Fin 4 → ℝ) → Fin n × Fin 4 → ℝ :=
  fbBellman D.feas hfeas D.ret D.kern

/-- **LS, Exercise 18.5(a), (c)**: for `0 ≤ β < 1` and valid probabilities (any upgrade
probability `δ_up ∈ [0, 1]`), the four Bellman equations have a unique solution. -/
theorem exercise_18_5_a {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty)
    (hD : D.Valid) (hβ0 : 0 ≤ D.β) (hβ1 : D.β < 1) :
    ∃! v, ex185Bellman D hfeas v = v := by
  refine fb_exists_unique D.feas hfeas D.ret D.kern (fun x a y => ?_) hβ0 hβ1 fun x a => ?_
  · exact fb_grid_kern_nonneg hβ0 (ex185_trans_nonneg hD x.2 a) y
  · simp only [Ex185.kern]
    rw [fb_grid_kern_mass, ex185_trans_sum, mul_one]

/-- **LS, Exercise 18.5(c), p. 832**: with the upgrade probability `δ_up`, a bad job (not quit)
becomes a good one with probability `(1 − δ_b)δ_up`; at `δ_up = 0` the transition is that of
part (a), `(0, 1 − δ_b, δ_b, 0)`. -/
theorem exercise_18_5_c {n q : ℕ} (D : Ex185 n q) (a : Ex185.Act n q) (hquit : a.2.2.2 = false) :
    D.trans 1 a = ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0] ∧
      (D.δup = 0 → D.trans 1 a = ![0, 1 - D.δb, D.δb, 0]) := by
  have h : D.trans 1 a = ![(1 - D.δb) * D.δup, (1 - D.δb) * (1 - D.δup), D.δb, 0] := by
    simp [Ex185.trans, hquit]
  refine ⟨h, fun h0 => ?_⟩
  rw [h, h0]
  simp

/-- The chain on `(a, state)` induced by a policy. -/
noncomputable def ex185Chain {n q : ℕ} (D : Ex185 n q) (pol : Fin n × Fin 4 → Ex185.Act n q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun x y => if (pol x).1 = y.1 then D.trans x.2 (pol x) y.2 else 0

/-- **LS, Exercise 18.5(b), p. 832: a stationary stochastic equilibrium**: the value functions
solve the Bellman equations, a policy attains them, `λ` is a stationary distribution of the
induced chain over (assets, employment state), and the flat tax balances the
unemployment-insurance budget, `τ ∑ λ · earnings = b ∑_a λ(a, eligible)`. -/
structure Ex185Eqm {n q : ℕ} (D : Ex185 n q) (hfeas : ∀ x, (D.feas x).Nonempty) where
  v : Fin n × Fin 4 → ℝ
  pol : Fin n × Fin 4 → Ex185.Act n q
  lam : Fin n × Fin 4 → ℝ
  bellman : ex185Bellman D hfeas v = v
  feasible : ∀ x, pol x ∈ D.feas x
  attains : ∀ x, v x = D.ret x (pol x) + ∑ y, D.kern x (pol x) y * v y
  prob : sgProb lam
  stationary : lam ᵥ* ex185Chain D pol = lam
  budget : D.τ * ∑ x, lam x * D.earnings x.2 (pol x) = D.b * ∑ a, lam (a, 2)

/-- A one-point economy for Exercise 18.5: no separations (`δ_g = 0`), no benefits, no tax. -/
noncomputable def ex185OnePoint (β : ℝ) (U : ℝ → ℝ → ℝ) : Ex185 1 1 where
  A := fun _ => 0
  hv := fun _ => 1
  R := 1
  β := β
  wg := 1
  wb := 1
  b := 0
  τ := 0
  δg := 0
  δb := 0
  δup := 0
  φ := 0
  mg := 0
  mb := 0
  U := U

theorem ex185_onePoint_feas (β : ℝ) (U : ℝ → ℝ → ℝ) (x : Fin 1 × Fin 4)
    (a : Ex185.Act 1 1) : a ∈ (ex185OnePoint β U).feas x := by
  rcases a with ⟨a1, h, t, qt⟩
  cases qt <;> simp only [Ex185.feas, ex185OnePoint, Ex185.income] <;>
    split_ifs <;> norm_num

/-- **LS, Exercise 18.5(b): the definition is not vacuous**: in the one-point economy with no
separations, every worker in a good job, `λ = δ_{(0, good)}`, is a stationary equilibrium. -/
theorem exercise_18_5_b {β : ℝ} {U : ℝ → ℝ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (Ex185Eqm (ex185OnePoint β U)
      (fun x => ⟨(0, 0, 0, false), ex185_onePoint_feas β U x _⟩)) := by
  set D := ex185OnePoint β U
  have hfeas : ∀ x, (D.feas x).Nonempty := fun x => ⟨(0, 0, 0, false),
    ex185_onePoint_feas β U x _⟩
  have hD : D.Valid := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨le_rfl, zero_le_one⟩, fun a => by simp [D, ex185OnePoint, Ex185.arrival]⟩
  obtain ⟨v, hv, -⟩ := exercise_18_5_a D hfeas hD hβ0 hβ1
  choose pol hpol using fun x => fb_attained D.feas hfeas D.ret D.kern v x
  refine ⟨⟨v, pol, fun x => if x.2 = 0 then 1 else 0, hv, fun x => (hpol x).1,
    fun x => ?_, ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩, ?_, ?_⟩⟩
  · rw [← (hpol x).2]
    exact (congrFun hv x).symm
  · rw [Fintype.sum_prod_type]
    simp
  · funext y
    have h0 : (ex185OnePoint β U).trans 0 (pol (0, 0)) = ![1, 0, 0, 0] := by
      simp [Ex185.trans, ex185OnePoint]
    fin_cases y <;> simp [vecMul, dotProduct, ex185Chain, Fintype.sum_prod_type,
      h0, Fin.fin_one_eq_zero]
  · simp [ex185OnePoint]

/-! ### Exercise 18.6 -/

/-- **LS, Exercise 18.6(a), p. 833**: Huggett's equilibrium (Miao's `BWHuggettEqm`) is not
vacuous: the cycle economy with debt limit `1/4` has one with `r = 0`. -/
theorem exercise_18_6_a : ∃ eqm : BWHuggettEqm bw_cycle (1 / 4), eqm.r = 0 :=
  bw_cycle_huggett

/-- **LS, Exercise 18.6(b), p. 833**: the cross-section CDF `F` of net assets is the CDF of the
asset marginal of the equilibrium distribution `Λ(a, s)`: `F(x) = Λ{(a, s) : a ≤ x}`. -/
theorem exercise_18_6_b {E : Type*} [MeasurableSpace E] (Λ : Measure (ℝ × E))
    [IsProbabilityMeasure Λ] (x : ℝ) :
    ENNReal.ofReal (cdf (Λ.map Prod.fst) x) = Λ {p | p.1 ≤ x} := by
  have : IsProbabilityMeasure (Λ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  rw [ofReal_cdf, Measure.map_apply measurable_fst measurableSet_Iic]
  rfl

/-- **LS, Exercise 18.6(e), p. 834**: a stationary Bewley equilibrium with valued unbacked fiat
currency is a stationary solution at `r = 0`, `φ = 0` with `Ea(0) = M/p > 0`; it exists in the
cycle economy for every money stock (price level `p = 4M`). -/
theorem exercise_18_6_e (M : ℝ) (hM : 0 < M) :
    ∃ p, 0 < p ∧ M / p ∈ bw_cycle.EaSet 0 0 bw_cycle.e := by
  obtain ⟨hp, he, hE⟩ := bw_cycle_fiat M hM
  exact ⟨4 * M, hp, he ▸ hE⟩

/-- The (generalised) inverse of a CDF, `G⁻¹(i) = inf{x : i ≤ G(x)}`. -/
noncomputable def exQuantile (G : ℝ → ℝ) (i : ℝ) : ℝ := sInf {x | i ≤ G x}

/-- The Galois property of the quantile function: for `i ∈ (0, 1)`,
`G⁻¹(i) ≤ x ↔ i ≤ G(x)` (`G` the CDF of a probability measure: monotone, right-continuous,
limits `0` and `1`). -/
theorem exercise_18_6_galois (ν : Measure ℝ) [IsProbabilityMeasure ν] {i : ℝ} (hi0 : 0 < i)
    (hi1 : i < 1) (x : ℝ) : exQuantile (cdf ν) i ≤ x ↔ i ≤ cdf ν x := by
  set S := {x | i ≤ cdf ν x} with hS
  have hne : S.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hi1)).exists
    exact ⟨y, hy.le⟩
  have hbdd : BddBelow S := by
    obtain ⟨x0, hx0⟩ := Filter.eventually_atBot.1
      ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hi0))
    refine ⟨x0, fun y hy => ?_⟩
    by_contra hlt
    have := hx0 y (le_of_lt (not_le.1 hlt))
    exact absurd hy (not_le.2 this)
  constructor
  · intro h
    have hq : i ≤ cdf ν (sInf S) := by
      have hcont : ContinuousWithinAt (cdf ν) (Set.Ioi (sInf S)) (sInf S) :=
        ((cdf ν).right_continuous (sInf S)).mono Set.Ioi_subset_Ici_self
      have hev : ∀ᶠ y in 𝓝[>] (sInf S), i ≤ cdf ν y :=
        eventually_nhdsWithin_of_forall fun y hy => by
          obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy
          exact le_trans hs (monotone_cdf ν hsy.le)
      exact ge_of_tendsto hcont hev
    exact hq.trans (monotone_cdf ν h)
  · intro h
    exact csInf_le hbdd h

/-- The quantile function is monotone on `(0, 1)`. -/
theorem ex186_quantile_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] {i i' : ℝ}
    (hi0 : 0 < i) (hi' : i' < 1) (hii : i ≤ i') :
    exQuantile (cdf ν) i ≤ exQuantile (cdf ν) i' := by
  have h1 := (exercise_18_6_galois ν (hi0.trans_le hii) hi' (exQuantile (cdf ν) i')).1 le_rfl
  exact (exercise_18_6_galois ν hi0 (hii.trans_lt hi') _).2 (hii.trans h1)

/-- **LS, Exercise 18.6(f) and footnote 25, p. 834 (the inverse probability integral transform)**:
if `i` is uniform on `(0, 1)` and `G` is the CDF of `ν`, then `G⁻¹(i)` has CDF `G`:
`Leb{i ∈ (0, 1) : G⁻¹(i) ≤ x} = ν(−∞, x] = G(x)`. -/
theorem exercise_18_6_f_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf ν) i ≤ x} = ν (Set.Iic x) := by
  have hset : {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf ν) i ≤ x} =
      Set.Ioo 0 1 ∩ Set.Iic (cdf ν x) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, (exercise_18_6_galois ν hi.1 hi.2 x).1 h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, (exercise_18_6_galois ν hi.1 hi.2 x).2 h⟩
  rw [hset, ← ofReal_cdf]
  have h0 := cdf_nonneg ν x
  rcases (cdf_le_one ν x).lt_or_eq with h1 | h1
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf ν x) = Set.Ioc 0 (cdf ν x) := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨h2, lt_of_le_of_lt h3 h1⟩, h3⟩
    rw [this, Real.volume_Ioc, sub_zero]
  · have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf ν x) = Set.Ioo 0 1 := by
      rw [h1]
      exact Set.inter_eq_left.2 fun i hi => le_of_lt hi.2
    rw [this, Real.volume_Ioo, h1, sub_zero]

/-- **LS, Exercise 18.6(f) (the transfer scheme)**: with `F`, `G` the CDFs of the Huggett and
Bewley wealth distributions and agents `i` uniform on `(0, 1)` holding `a_F(i) = F⁻¹(i)`, the
transfer `T̃(i) = G⁻¹(i) − F⁻¹(i)` (in time-0 goods) gives `a_G(i) = a_F(i) + T̃(i) = G⁻¹(i)`,
whose CDF is `G`, and (i) preserves ranks: `a_F` and `a_G` are both nondecreasing in `i`. -/
theorem exercise_18_6_f (νF νG : Measure ℝ) [IsProbabilityMeasure νF] [IsProbabilityMeasure νG]
    (x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ exQuantile (cdf νF) i +
      (exQuantile (cdf νG) i - exQuantile (cdf νF) i) ≤ x} = νG (Set.Iic x) ∧
    ∀ i i', 0 < i → i' < 1 → i ≤ i' →
      exQuantile (cdf νF) i ≤ exQuantile (cdf νF) i' ∧
      exQuantile (cdf νF) i + (exQuantile (cdf νG) i - exQuantile (cdf νF) i) ≤
        exQuantile (cdf νF) i' + (exQuantile (cdf νG) i' - exQuantile (cdf νF) i') := by
  refine ⟨?_, fun i i' hi0 hi' hii => ⟨ex186_quantile_mono νF hi0 hi' hii, ?_⟩⟩
  · simp only [add_sub_cancel]
    exact exercise_18_6_f_quantile νG x
  · simp only [add_sub_cancel]
    exact ex186_quantile_mono νG hi0 hi' hii

/-- **Correction to LS, Exercise 18.6(f)**: with the printed `a_B(i) = (1 + r₀)a_H(i) + T̃(i)` and
the hint's `T̃ = G⁻¹ − F⁻¹`, the Bewley assets need not have CDF `G`. With `F = G` the CDF of a
unit mass at `1` and `r₀ = 1`, `a_B(i) = 2` for all `i`, so `Leb{a_B ≤ 1} = 0 ≠ 1 = G(1)`. -/
theorem exercise_18_6_f_printed_false :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + 1) * exQuantile (cdf (Measure.dirac (1 : ℝ))) i +
      (exQuantile (cdf (Measure.dirac (1 : ℝ))) i - exQuantile (cdf (Measure.dirac (1 : ℝ))) i)
        ≤ 1} ≠ Measure.dirac (1 : ℝ) (Set.Iic 1) := by
  have hempty : {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + 1) * exQuantile (cdf (Measure.dirac (1 : ℝ))) i +
      (exQuantile (cdf (Measure.dirac (1 : ℝ))) i - exQuantile (cdf (Measure.dirac (1 : ℝ))) i)
        ≤ 1} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hi h
    have hq : exQuantile (cdf (Measure.dirac (1 : ℝ))) i ≤ 1 / 2 := by linarith
    have h2 := (exercise_18_6_galois (Measure.dirac (1 : ℝ)) hi.1 hi.2 (1 / 2)).1 hq
    have h3 : ENNReal.ofReal (cdf (Measure.dirac (1 : ℝ)) (1 / 2)) = 0 := by
      rw [ofReal_cdf, Measure.dirac_apply' _ measurableSet_Iic]
      simp only [Set.indicator, Set.mem_Iic]
      norm_num
    rw [ENNReal.ofReal_eq_zero] at h3
    linarith [hi.1]
  rw [hempty, measure_empty, Measure.dirac_apply' _ measurableSet_Iic]
  simp

/-- **LS, Exercise 18.6(f), corrected**: with `a_B(i) = (1 + r₀)a_H(i) + T̃(i)` as printed, the
transfer `T̃(i) = G⁻¹(i) − (1 + r₀)F⁻¹(i)` moves the distribution to `G` and preserves ranks. -/
theorem exercise_18_6_f_corrected (νF νG : Measure ℝ) [IsProbabilityMeasure νF]
    [IsProbabilityMeasure νG] (r0 x : ℝ) :
    volume {i | i ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + r0) * exQuantile (cdf νF) i +
      (exQuantile (cdf νG) i - (1 + r0) * exQuantile (cdf νF) i) ≤ x} = νG (Set.Iic x) := by
  simp only [add_sub_cancel]
  exact exercise_18_6_f_quantile νG x

/-! ### Exercise 18.7 -/

/-- **LS, Exercise 18.7(a), p. 835**: solving the monetary authority's budget
`A_{t+1} = A_t + (M_{t+1} − M_t)/p`, `A₀ = 0`, backwards gives `A_t = (M_t − M₀)/p`. -/
theorem exercise_18_7_a {A M : ℕ → ℝ} {p : ℝ} (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (t : ℕ) :
    A t = (M t - M 0) / p := by
  induction t with
  | zero => rw [hA0]; ring
  | succ t ih => rw [h1, ih]; ring

/-- **LS, Exercise 18.7(b)**: if the constant price level satisfies `Ea(0) = M₀/p`, the
securities-market condition `A_{t+1} + Ea(0) = M_{t+1}/p` holds at the same `p` for every
purchase sequence `{A_{t+1}}` and money supply satisfying the budget. -/
theorem exercise_18_7_b {A M : ℕ → ℝ} {p Ea0 : ℝ} (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (hEa : Ea0 = M 0 / p) (t : ℕ) :
    A (t + 1) + Ea0 = M (t + 1) / p := by
  rw [exercise_18_7_a hA0 h1, hEa]
  ring

/-- **LS, Exercise 18.7(c)**: the market condition at any date pins the price level at
`p = M₀/Ea(0)`, which depends on `M₀` only (not on `M_t`, `t ≥ 1`: inside money is not
inflationary) and rises with `M₀` (outside money is). -/
theorem exercise_18_7_c {A M : ℕ → ℝ} {p Ea0 : ℝ} (hp : 0 < p) (hEa : 0 < Ea0) (hA0 : A 0 = 0)
    (h1 : ∀ t, A (t + 1) = A t + (M (t + 1) - M t) / p) (t : ℕ)
    (h2 : A (t + 1) + Ea0 = M (t + 1) / p) :
    p = M 0 / Ea0 ∧ ∀ M0', M 0 < M0' → M 0 / Ea0 < M0' / Ea0 := by
  rw [exercise_18_7_a hA0 h1] at h2
  have h3 : Ea0 = M 0 / p := by
    field_simp at h2 ⊢
    linarith
  have hM0 : M 0 ≠ 0 := by
    intro h; rw [h, zero_div] at h3; linarith
  refine ⟨?_, fun M0' hM => div_lt_div_of_pos_right hM hEa⟩
  rw [h3]
  field_simp

end LS.IncompleteMarkets
