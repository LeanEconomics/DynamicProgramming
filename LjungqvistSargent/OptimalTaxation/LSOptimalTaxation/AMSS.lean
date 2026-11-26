/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import LSOptimalTaxation.TaxSmoothing

/-!
# Taxation without state-contingent debt (LS §16.15, pp. 705–716)

Ljungqvist and Sargent (LS), §16.15, following Aiyagari, Marcet, Sargent and Seppälä (2002):
the Lucas–Stokey economy with one-period risk-free debt only. On the event tree the debt
maturing at every successor of `sᵗ` is the same number `b_{t+1}(sᵗ)`.

* The Euler equation (16.15.3) and the surplus (16.15.4) (`eq_16_15_3`, `eq_16_15_4`); the
  budget (16.15.5) (`eq_16_15_5`); **the forward solution (16.15.6)–(16.15.8)** under the
  natural debt limit (`eq_16_15_6`) and the measurability restriction: the right side of
  (16.15.8) divided by `βᵗπ u_c` is the same at all successors of a node (`eq_16_15_8`).
* Abel summation on the event tree: with the cumulative multiplier `Ψ(sᵗ) = Ψ(sᵗ⁻¹) + γ(sᵗ)`
  (16.15.10b), `∑ Ψ a = ∑_{nodes} γ · (sum of a over the descendants)`, for any horizon
  (`amTree`, `amPsi`, `amGam`, `am_tree_eq`, `am_abel`), hence the Lagrangian (16.15.10a)
  (`eq_16_15_10a`).
* The first-order conditions (16.15.11a,b) (`eq_16_15_11a`, `eq_16_15_11b`) and the
  covariance decomposition (16.15.12) (`eq_16_15_12`); with quasi-linear utility `Ψ` is a
  martingale on the tree (`am_martingale_tree`), and a nonnegative martingale converges almost
  surely (Doob; `am_doob`). Without uncertainty the multiplier stops moving
  (`am_deterministic`). If `γ = 0`, (16.15.11a) is the Lucas–Stokey condition (16.12.4) with
  `Φ = Ψ` (`am_tail_is_ls`); if `Ψ = γ = 0` the labour tax is zero (`am_tail_first_best`).
* Example 3 revisited: (16.15.13) for `u = c + H(ℓ)` (`eq_16_15_13`), and from (16.15.14)–
  (16.15.15), `c̃ < c₀` and the labour tax rises after `g_T = g > 0` (`am_ctilde_lt_c0`).

The limit `Ψ_∞ = 0` claimed for sufficiently random purchases (AMSS, p. 711) is not formalised:
it is beyond the text (footnote 18 disputes the published argument).
-/

namespace LS.OptimalTaxation

open Filter Topology MeasureTheory Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- **(16.15.3)** (LS, p. 706): the Euler equation for the risk-free bond, `u_c/R = β∑π u_c'`,
gives `1/R = ∑ βπ u_c'/u_c`. -/
theorem eq_16_15_3 {β uc R : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0)
    (heul : uc / R = β * ∑ s, pc s * ucs s) : 1 / R = ∑ s, β * pc s * ucs s / uc := by
  have e : ∑ s, β * pc s * ucs s / uc = (β * ∑ s, pc s * ucs s) / uc := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, ← heul]
  field_simp

/-- **(16.15.4)** (LS, p. 706): with (16.12.1) and (16.15.2) the net-of-interest surplus is
`τⁿn − g − T = (1 − u_ℓ/u_c)(c + g) − g − T = z(c, g, T)`. -/
theorem eq_16_15_4 {uc ul c n g τ T : ℝ} (huc : uc ≠ 0) (hfeas : c + g = n)
    (h5a : ul = uc * (1 - τ)) : τ * n - g - T = (1 - ul / uc) * (c + g) - g - T := by
  subst hfeas h5a
  field_simp
  ring

/-- **(16.15.5)** (LS, p. 706): substituting (16.15.3) and (16.15.4) into (16.15.1),
`b_t = z + b_{t+1}∑ βπ u_c'/u_c`. -/
theorem eq_16_15_5 {β uc R b bn z : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0)
    (heul : uc / R = β * ∑ s, pc s * ucs s) (h151 : b = z + bn / R) :
    b = z + bn * ∑ s, β * pc s * ucs s / uc := by
  rw [h151, ← eq_16_15_3 huc heul]
  ring

/-- **(16.15.6)–(16.15.8)** (LS, pp. 706–707): with risk-free debt (`b(s, sᵗ) = b_{t+1}(sᵗ)` at
every successor), the budgets (16.15.5) and a vanishing remainder (the natural debt limit),
`βᵗπ_t u_c b_t` is the limit of the discounted surpluses `∑ βʲπ u_c z`; at the root this is
(16.15.7) and at every node (16.15.8). -/
theorem eq_16_15_6 {β : ℝ} {P : POProb S} {uc b bn z p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hrf : ∀ s h, b (s :: h) = bn h) (hbud : ∀ h, b h = z h + bn h * ∑ s, p (s :: h))
    (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h') h J)
      atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * z h') h j) atTop
      (𝓝 (β ^ h.length * P.pr h * uc h * b h)) := by
  refine sm_forward_tendsto (X := fun h' => β ^ h'.length * P.pr h' * uc h' * b h') ?_ h htvc
  intro h'
  refine sm_weighted_budget (hP h') (huc h') (fun s => hp s h') ?_
  rw [hbud h', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [hrf]; ring

/-- **(16.15.8)**, measurability (LS, p. 707): under the hypotheses of `eq_16_15_6`, the limits
`L(s)` of the forward sums at the successors `s` of `sᵗ`, divided by `β^{t+1}π u_c(s)`, coincide:
the right side of (16.15.8) is measurable with respect to `sᵗ`. -/
theorem eq_16_15_8 {β : ℝ} {P : POProb S} {uc b bn z p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0) (hβ : β ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hrf : ∀ s h, b (s :: h) = bn h) (hbud : ∀ h, b h = z h + bn h * ∑ s, p (s :: h))
    (h : List S) (L : S → ℝ)
    (htvc : ∀ s, Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h')
      (s :: h) J) atTop (𝓝 0))
    (hL : ∀ s, Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * z h') (s :: h) j) atTop (𝓝 (L s)))
    (s s' : S) :
    L s / (β ^ (s :: h).length * P.pr (s :: h) * uc (s :: h)) =
      L s' / (β ^ (s' :: h).length * P.pr (s' :: h) * uc (s' :: h)) := by
  have key : ∀ r, L r / (β ^ (r :: h).length * P.pr (r :: h) * uc (r :: h)) = bn h := by
    intro r
    have e := tendsto_nhds_unique (hL r) (eq_16_15_6 hP huc hp hrf hbud (r :: h) (htvc r))
    rw [e, hrf]
    have := hP (r :: h)
    have := huc (r :: h)
    field_simp
  rw [key, key]

/-- The sum of `a` over the node `h` and its descendants up to `n` periods later. -/
noncomputable def amTree (a : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => a h
  | h, n + 1 => a h + ∑ s, amTree a (s :: h) n

/-- The cumulative multiplier (16.15.10b): `Ψ(s⁰) = γ(s⁰)`, `Ψ(s, sᵗ) = Ψ(sᵗ) + γ(s, sᵗ)`. -/
def amPsi (γ : List S → ℝ) : List S → ℝ
  | [] => γ []
  | s :: h => amPsi γ h + γ (s :: h)

/-- The finite-horizon multiplier terms of (16.15.10a): every node within `n` periods of `h`
contributes `γ` times the sum of `a` over its descendants up to the horizon. -/
noncomputable def amGam (γ a : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => γ h * a h
  | h, n + 1 => γ h * amTree a h (n + 1) + ∑ s, amGam γ a (s :: h) n

/-- `amTree a h n` is the sum of the node sums of `a` at dates `0, …, n` after `h`. -/
theorem am_tree_eq (a : List S → ℝ) (n : ℕ) (h : List S) :
    amTree a h n = ∑ j ∈ Finset.range (n + 1), stNodeSum a h j := by
  induction n generalizing h with
  | zero => simp [amTree, stNodeSum]
  | succ n ih =>
    rw [amTree, Finset.sum_range_succ' _ (n + 1)]
    simp only [ih, stNodeSum]
    rw [Finset.sum_comm, add_comm]

/-- Abel summation on the event tree (LS, (16.15.10), p. 708, footnote 16): for every node and
horizon, `∑ Ψ a = (Ψ(h) − γ(h)) ∑ a + ∑_{nodes h'} γ(h') ∑_{descendants of h'} a`. -/
theorem am_abel (γ a : List S → ℝ) (n : ℕ) (h : List S) :
    amTree (fun h' => amPsi γ h' * a h') h n =
      (amPsi γ h - γ h) * amTree a h n + amGam γ a h n := by
  induction n generalizing h with
  | zero => simp only [amTree, amGam]; ring
  | succ n ih =>
    have e : ∀ s, (amPsi γ (s :: h) - γ (s :: h)) * amTree a (s :: h) n + amGam γ a (s :: h) n =
        amPsi γ h * amTree a (s :: h) n + amGam γ a (s :: h) n := fun s => by
      simp only [amPsi, add_sub_cancel_right]
    simp only [amTree, amGam]
    rw [Finset.sum_congr rfl fun s _ => (ih (s :: h)).trans (e s), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring

/-- **(16.15.10a)** (LS, p. 708), for every horizon `n`: with `a = βᵗπ u_c z`, `D = βᵗπ u_c b`
and the cumulative multiplier `Ψ` of (16.15.10b), the Lagrangian with the multipliers `γ` on the
constraints (16.15.9) (each constraint's sum taken to the horizon) equals
`∑ [βᵗπ u + Ψ a − γ D]`. -/
theorem eq_16_15_10a (U γ a D : List S → ℝ) (n : ℕ) :
    amTree U [] n + amGam γ a [] n - amTree (fun h => γ h * D h) [] n =
      amTree (fun h => U h + amPsi γ h * a h - γ h * D h) [] n := by
  have e := am_abel γ a n []
  simp only [amPsi, sub_self, zero_mul, zero_add] at e
  rw [← e]
  simp only [am_tree_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← st_nodeSum_add,
    ← st_nodeSum_sub]

/-- **(16.15.11a)** (LS, p. 709): along `c ↦ (c, 1 − c − g)`, with `U' = u_c − u_ℓ`,
`(u_c)' = u_cc − u_cℓ` and `z' = z_c`, the node term `u + Ψ u_c z − γ u_c b` of (16.15.10a) has
derivative `u_c − u_ℓ + Ψ[(u_cc − u_cℓ)z + u_c z_c] − γ(u_cc − u_cℓ)b`. -/
theorem eq_16_15_11a {Ψ γ b c uc ul ucc ucl zc : ℝ} {U Uc z : ℝ → ℝ}
    (hU : HasDerivAt U (uc - ul) c) (hUc : HasDerivAt Uc (ucc - ucl) c) (hz : HasDerivAt z zc c)
    (h1 : Uc c = uc) :
    HasDerivAt (fun x => U x + Ψ * (Uc x * z x) - γ * (Uc x * b))
      (uc - ul + Ψ * ((ucc - ucl) * z c + uc * zc) - γ * ((ucc - ucl) * b)) c := by
  have := (hU.add ((hUc.mul hz).const_mul Ψ)).sub ((hUc.mul_const b).const_mul γ)
  convert this using 1
  rw [h1]

/-- **(16.15.11b)** (LS, p. 709): `b_{t+1}(sᵗ)` enters (16.15.10a) through
`−∑_{s} κπ(s)γ(s)u_c(s)b_{t+1}` (`κ = β^{t+1}π_t > 0`); its derivative is
`−κ E_t[γ_{t+1}u_{c,t+1}]`, which vanishes iff `E_t[γ_{t+1}u_{c,t+1}] = 0`. -/
theorem eq_16_15_11b {κ x : ℝ} {pc γ ucs : S → ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun y => -∑ s, κ * pc s * γ s * ucs s * y)
      (-(κ * ∑ s, pc s * (γ s * ucs s))) x ∧
      (-(κ * ∑ s, pc s * (γ s * ucs s)) = 0 ↔ ∑ s, pc s * (γ s * ucs s) = 0) := by
  constructor
  · have e : (fun y => -∑ s, κ * pc s * γ s * ucs s * y) =
        fun y => (-(κ * ∑ s, pc s * (γ s * ucs s))) * y := by
      funext y
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    simpa using (hasDerivAt_id x).const_mul (-(κ * ∑ s, pc s * (γ s * ucs s)))
  · rw [neg_eq_zero, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hκ, Or.inr⟩

/-- **(16.15.12)** (LS, p. 711): substituting (16.15.10b) into (16.15.11b),
`E_t[(Ψ_{t+1} − Ψ_t)u_{c,t+1}] = 0`, gives `Ψ_t = E_t[Ψ_{t+1}u_c]/E_t u_c
= E_tΨ_{t+1} + cov_t(Ψ_{t+1}, u_c)/E_t u_c`. -/
theorem eq_16_15_12 {Ψ : ℝ} {pc Ψs ucs : S → ℝ} (hp : ∑ s, pc s = 1)
    (hE : ∑ s, pc s * ucs s ≠ 0) (h11b : ∑ s, pc s * ((Ψs s - Ψ) * ucs s) = 0) :
    Ψ = (∑ s, pc s * (Ψs s * ucs s)) / ∑ s, pc s * ucs s ∧
      Ψ = ∑ s, pc s * Ψs s + (∑ s, pc s * ((Ψs s - ∑ r, pc r * Ψs r) *
        (ucs s - ∑ r, pc r * ucs r))) / ∑ s, pc s * ucs s := by
  have e1 : ∑ s, pc s * (Ψs s * ucs s) = Ψ * ∑ s, pc s * ucs s := by
    have : ∀ s, pc s * ((Ψs s - Ψ) * ucs s) = pc s * (Ψs s * ucs s) - Ψ * (pc s * ucs s) :=
      fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_sub_distrib, ← Finset.mul_sum]
      at h11b
    linarith
  set A := ∑ r, pc r * Ψs r
  set B := ∑ r, pc r * ucs r
  have ecov : ∑ s, pc s * ((Ψs s - A) * (ucs s - B)) = ∑ s, pc s * (Ψs s * ucs s) - A * B := by
    have : ∀ s, pc s * ((Ψs s - A) * (ucs s - B)) =
        pc s * (Ψs s * ucs s) - A * (pc s * ucs s) - B * (pc s * Ψs s) + A * B * pc s :=
      fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp]
    ring
  refine ⟨by rw [e1]; field_simp, ?_⟩
  rw [ecov, e1]
  field_simp
  ring

/-- LS, p. 711: with utility linear in consumption, `u_c` is a constant `u ≠ 0` and (16.15.12)
reduces to `Ψ_t = E_tΨ_{t+1}`: `Ψ` is a martingale on the event tree. -/
theorem am_martingale_tree {Ψ u : ℝ} {pc Ψs : S → ℝ} (hp : ∑ s, pc s = 1) (hu : u ≠ 0)
    (h11b : ∑ s, pc s * ((Ψs s - Ψ) * u) = 0) : Ψ = ∑ s, pc s * Ψs s := by
  have e : ∀ s, pc s * ((Ψs s - Ψ) * u) = u * (pc s * Ψs s) - Ψ * u * pc s := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp] at h11b
  have h11b : u * (∑ s, pc s * Ψs s - Ψ) = 0 := by linear_combination h11b
  rcases mul_eq_zero.1 h11b with h | h
  · exact absurd h hu
  · linarith

/-- LS, p. 711: by Doob's theorem a nonnegative martingale `Ψ_t` converges almost surely (it is
bounded in `L¹`, `E|Ψ_t| = EΨ_t = EΨ₀`). -/
theorem am_doob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {Ψ : ℕ → Ω → ℝ} (hm : Martingale Ψ ℱ μ)
    (hnn : ∀ n ω, 0 ≤ Ψ n ω) : ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => Ψ n ω) atTop (𝓝 c) := by
  refine hm.submartingale.exists_ae_tendsto_of_bdd (R := (∫ ω, Ψ 0 ω ∂μ).toNNReal)
    fun n => le_of_eq ?_
  change _ = ENNReal.ofReal _
  have hint : ∫ ω, Ψ n ω ∂μ = ∫ ω, Ψ 0 ω ∂μ := by
    have := hm.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simpa using this.symm
  rw [eLpNorm_one_eq_lintegral_enorm (hm.integrable n).aestronglyMeasurable, ← hint,
    ofReal_integral_eq_lintegral_ofReal (hm.integrable n) (Filter.Eventually.of_forall (hnn n))]
  exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)

/-- LS, §16.15.1, p. 710: once purchases are deterministic, a single successor state carries
all the probability; (16.15.11b) then forces `γ_{t+1} = 0`, so `Ψ_{t+1} = Ψ_t`. -/
theorem am_deterministic [DecidableEq S] {Ψ : ℝ} {pc γ ucs : S → ℝ} {s1 : S}
    (hpc : ∀ s, pc s = if s = s1 then 1 else 0) (hu : ucs s1 ≠ 0)
    (h11b : ∑ s, pc s * (γ s * ucs s) = 0) : γ s1 = 0 ∧ Ψ + γ s1 = Ψ := by
  simp only [hpc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h11b
  have : γ s1 = 0 := (mul_eq_zero.1 h11b).resolve_right hu
  exact ⟨this, by rw [this, add_zero]⟩

/-- LS, p. 712: with `Ψ = γ = 0`, (16.15.11a) gives `u_c = u_ℓ`, hence by (16.15.2) `τⁿ = 0`. -/
theorem am_tail_first_best {Ψ γ b uc ul ucc ucl z zc τ : ℝ} (hΨ : Ψ = 0) (hγ : γ = 0)
    (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ))
    (h11a : uc - ul + Ψ * ((ucc - ucl) * z + uc * zc) - γ * ((ucc - ucl) * b) = 0) : τ = 0 := by
  subst hΨ hγ
  exact lu_phi_zero_tax huc h5a (by linarith)

/-- LS, pp. 709–710: if `γ_t = 0` (and `T = 0`), the first-order condition (16.15.11a), with
`z(c) = c − u_ℓ(c + g)/u_c` from (16.15.4) and its derivative `z_c`, is the Lucas–Stokey condition
(16.12.4) with `Φ = Ψ`. -/
theorem am_tail_is_ls {Ψ uc ul ucc ucl ull c g zc : ℝ} {Uc Ul : ℝ → ℝ}
    (hUc : HasDerivAt Uc (ucc - ucl) c) (hUl : HasDerivAt Ul (ucl - ull) c) (h1 : Uc c = uc)
    (h2 : Ul c = ul) (huc : uc ≠ 0) (hz : HasDerivAt (fun x => x - Ul x * (x + g) / Uc x) zc c) :
    uc - ul + Ψ * ((ucc - ucl) * (c - ul * (c + g) / uc) + uc * zc) = 0 ↔
      (1 + Ψ) * uc + Ψ * (c * ucc - (c + g) * ucl) =
        (1 + Ψ) * ul + Ψ * (c * ucl - (c + g) * ull) := by
  have hz' := (hasDerivAt_id c).sub ((hUl.mul ((hasDerivAt_id c).add_const g)).div hUc
    (h1 ▸ huc))
  have ezc := hz.unique hz'
  simp only [id, Pi.mul_apply, h1, h2, mul_one] at ezc
  have key : uc - ul + Ψ * ((ucc - ucl) * (c - ul * (c + g) / uc) + uc * zc) =
      (1 + Ψ) * uc + Ψ * (c * ucc - (c + g) * ucl) -
        ((1 + Ψ) * ul + Ψ * (c * ucl - (c + g) * ull)) := by
    rw [ezc]
    field_simp
    ring
  rw [key, sub_eq_zero]

/-- **(16.15.13)** (LS, p. 713): for `u = c + H(ℓ)` (`u_c = 1`, `u_cc = u_cℓ = 0`,
`u_ℓ = H_ℓ`), the surplus `z(c) = (1 − H_ℓ(1 − c − g))(c + g) − g − T` has
`z_c = 1 − H_ℓ + H_ℓℓ(c + g)`, and (16.15.11a) becomes
`(1 + Ψ)(1 − H_ℓ) = −ΨH_ℓℓ(c + g)`. -/
theorem eq_16_15_13 {Ψ γ c g T b Hlv Hllv zc : ℝ} {Hl : ℝ → ℝ}
    (hH : HasDerivAt Hl Hllv (1 - c - g)) (hHl : Hl (1 - c - g) = Hlv)
    (hz : HasDerivAt (fun x => (1 - Hl (1 - x - g)) * (x + g) - g - T) zc c) :
    1 - Hlv + Ψ * ((0 - 0) * ((1 - Hlv) * (c + g) - g - T) + 1 * zc) - γ * ((0 - 0) * b) = 0 ↔
      (1 + Ψ) * (1 - Hlv) = -Ψ * Hllv * (c + g) := by
  have hin : HasDerivAt (fun x => 1 - x - g) (-1) c := by
    simpa using ((hasDerivAt_id c).const_sub 1).sub_const g
  have hcomp : HasDerivAt (fun x => Hl (1 - x - g)) (Hllv * -1) c := hH.comp c hin
  have hz' := (((hcomp.const_sub 1).mul ((hasDerivAt_id c).add_const g)).sub_const g).sub_const T
  have ezc := hz.unique hz'
  simp only [id, hHl] at ezc
  rw [ezc]
  constructor <;> intro h <;> linarith

/-- LS, §16.15.3, p. 714: with `H_ℓℓ < 0`, `H_ℓℓℓ > 0` on `(0, 1)`, `Ψ₀ > 0` and `γ_T > 0`,
the consumption levels `c₀` (16.15.14) and `c̃` (16.15.15) satisfy `c̃ < c₀`, and the labour tax
rate `τⁿ = 1 − H_ℓ(1 − c)` is higher after `g_T = g > 0`. -/
theorem am_ctilde_lt_c0 {Hl Hll Hlll : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Hl (Hll x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Hll (Hlll x) x)
    (hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Hll x < 0) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Hlll x)
    {Ψ0 γ c0 ct : ℝ} (hΨ : 0 < Ψ0) (hγ : 0 < γ) (hc0 : c0 ∈ Set.Ioo (0 : ℝ) 1)
    (hct : ct ∈ Set.Ioo (0 : ℝ) 1)
    (h14 : (1 + Ψ0) * (1 - Hl (1 - c0)) = -Ψ0 * Hll (1 - c0) * c0)
    (h15 : (1 + Ψ0 + γ) * (1 - Hl (1 - ct)) = -(Ψ0 + γ) * Hll (1 - ct) * ct) :
    ct < c0 ∧ 1 - Hl (1 - c0) < 1 - Hl (1 - ct) := by
  have hI : interior (Set.Ioo (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Ioo
  have hanti : StrictAntiOn Hl (Set.Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [hI] at hx; rw [(hd1 x hx).deriv]; exact hneg x hx)
  have hmono : StrictMonoOn Hll (Set.Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [hI] at hx; rw [(hd2 x hx).deriv]; exact hpos x hx)
  have m0 : 1 - c0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc0.2], by linarith [hc0.1]⟩
  have mt : 1 - ct ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hct.2], by linarith [hct.1]⟩
  have hD0 : 0 < -Hll (1 - c0) * c0 := mul_pos (neg_pos.2 (hneg _ m0)) hc0.1
  have hlt : ct < c0 := by
    by_contra hge
    have hge : c0 ≤ ct := le_of_not_gt hge
    have hN : Hl (1 - c0) ≤ Hl (1 - ct) := hanti.antitoneOn mt m0 (by linarith)
    have hHll : Hll (1 - ct) ≤ Hll (1 - c0) := hmono.monotoneOn mt m0 (by linarith)
    have hD : -Hll (1 - c0) * c0 ≤ -Hll (1 - ct) * ct :=
      mul_le_mul (by linarith) hge hc0.1.le (by linarith [hneg _ mt])
    have k1 : (Ψ0 + γ) * (-Hll (1 - ct) * ct) ≤ (1 + Ψ0 + γ) * (1 - Hl (1 - c0)) := by
      have := mul_le_mul_of_nonneg_left (show 1 - Hl (1 - ct) ≤ 1 - Hl (1 - c0) by linarith)
        (show (0 : ℝ) ≤ 1 + Ψ0 + γ by linarith)
      linarith
    have k2 : (Ψ0 + γ) * (-Hll (1 - c0) * c0) ≤ (Ψ0 + γ) * (-Hll (1 - ct) * ct) :=
      mul_le_mul_of_nonneg_left hD (by linarith)
    have k3 : (1 + Ψ0) * ((Ψ0 + γ) * (-Hll (1 - c0) * c0)) ≤
        (1 + Ψ0 + γ) * (Ψ0 * (-Hll (1 - c0) * c0)) := by
      have := mul_le_mul_of_nonneg_left (k2.trans k1) (show (0 : ℝ) ≤ 1 + Ψ0 by linarith)
      nlinarith
    nlinarith
  refine ⟨hlt, ?_⟩
  have := hanti m0 mt (by linarith)
  linarith

end LS.OptimalTaxation
