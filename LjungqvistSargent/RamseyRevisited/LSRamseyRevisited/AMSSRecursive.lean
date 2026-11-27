/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRamseyRevisited.QuadraticInstance

/-!
# Recursive formulation of the AMSS model (LS §20.3, pp. 864–868)

Ljungqvist and Sargent (LS), §20.3: the Aiyagari–Marcet–Sargent–Seppälä economy, in which only a
one-period risk-free bond is traded. At a node with current state `s₋ = sₜ₋₁` the successors are
`s ∈ S` with probabilities `Π(s|s₋)`.

* **(20.3.1)–(20.3.6)** (`eq_20_3_2`, `eq_20_3_3`, `eq_20_3_4`, `eq_20_3_5`, `eq_20_3_6`,
  `eq_20_3_8`). The Euler equation `u_c = βR E u_c′` and `(1 − τⁿ)u_c = u_ℓ` remove `R` and `τⁿ`
  from the budget (20.3.1). Then `xₜ = βbₜ₊₁Eₜu_c(sₜ₊₁) = u_c bₜ₊₁/Rₜ`, and (20.3.5) is
  `u_c x₋/(βEₜ₋₁u_c) = u_c c − u_ℓ n + x`. The measurability constraint: when (20.3.2) holds
  at every successor with the same `bₜ`, the right side of (20.3.6) is the same at all of them
  (`ar_measurability`).
* **The Bellman equation (20.3.7)–(20.3.8)** (`arObj`, `arUB`, `arAttains`) and the time-0
  problem (20.3.9)–(20.3.10) (`arTime0UB`).
* **(20.3.11)–(20.3.13)** (`eq_20_3_12`, `eq_20_3_13`): `V_x(x₋, s₋) = ∑ Π̌(s|s₋)V_x(x(s), s)`.
  This is proved by perturbing `x₋` and every `x(s)` together, as in
  `LSRamseyRevisited.ContinuationRamsey`. With `μ(s) = −βV_x(x(s), s)` (20.3.11) the envelope
  condition (20.3.12) follows. The twisted matrix `Π̌` is stochastic (footnote 4,
  `ar_twist_nonneg`, `ar_twist_sum`).
* **Quasi-linear preferences** (p. 868): `u = c + H(ℓ)` gives the first-order condition
  `(1 + μ(s))(1 − u_ℓ(s)) + μ(s)n(s)u_ℓℓ(s) = 0` (`ar_foc_n_ql`, `ar_eq_ql`). Here `μ(s) =
  −βV_x(x(s), s)`; the book's `V_x(x(s), x)` is a typo. If `μ → 0` with `n u_ℓℓ` bounded, then
  `u_ℓ → 1` and the labour tax tends to zero (`ar_tax_limit`).
-/

namespace LS.RamseyRevisited

open Filter Topology

variable {S : Type*} [Fintype S]

/-- **(20.3.2)** (LS, p. 865): from the budget (20.3.1) `b + (1 − τ)n = c + bₙ/R`, the Euler
equation `u_c = βR∑Π u_c′` and `(1 − τ)u_c = u_ℓ`,
`b + (u_ℓ/u_c)n = c + β(∑Π u_c′)bₙ/u_c`. -/
theorem eq_20_3_2 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    b + ul / uc * n = c + β * (∑ s, pc s * ucs s) * bn / uc := by
  have e1 : ul / uc = 1 - τ := by rw [← hl]; field_simp
  have hbS : β * ∑ s, pc s * ucs s ≠ 0 := by
    intro h; apply huc; rw [heul]; linear_combination R * h
  have e2 : bn / R = β * (∑ s, pc s * ucs s) * bn / uc := by
    rw [heul]
    field_simp
    rw [mul_assoc, mul_div_cancel_right₀ _ hbS]
  rw [e1, ← e2]
  exact h201

/-- **(20.3.3)** (LS, p. 865): multiplying (20.3.2) by `u_c`,
`u_c b + u_ℓ n = u_c c + β∑Π u_c′ bₙ`. -/
theorem eq_20_3_3 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn := by
  have h := eq_20_3_2 huc hR h201 heul hl
  have e : β * ∑ s, pc s * ucs s * bn = β * (∑ s, pc s * ucs s) * bn := by
    rw [← Finset.sum_mul]; ring
  rw [e]
  field_simp at h
  linear_combination h

/-- **(20.3.4)** (LS, p. 865): with the Euler equation, `x = βbₙ∑Π u_c′ = u_c bₙ/R`. -/
theorem eq_20_3_4 {β uc R bn : ℝ} {pc ucs : S → ℝ} (hR : R ≠ 0)
    (heul : uc = β * R * ∑ s, pc s * ucs s) :
    β * bn * ∑ s, pc s * ucs s = uc * bn / R := by
  rw [heul]; field_simp

/-- **(20.3.5)** (LS, p. 865): for `t ≥ 1`, with `x₋ = βbₜ∑Π(s̃|s₋)u_c(s̃)` (20.3.4 at `t − 1`)
and (20.3.3) at `t`, `u_c x₋/(β∑Π(s̃|s₋)u_c(s̃)) = u_c c − u_ℓ n + x`, where
`x = βbₜ₊₁∑Π u_c′`. -/
theorem eq_20_3_5 {β uc ul c n b bn xm x : ℝ} {pc ucs pcm ucsm : S → ℝ}
    (hE : β * ∑ s, pcm s * ucsm s ≠ 0) (hxm : xm = β * b * ∑ s, pcm s * ucsm s)
    (h203 : uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn)
    (hx : x = β * bn * ∑ s, pc s * ucs s) :
    uc * xm / (β * ∑ s, pcm s * ucsm s) = uc * c - ul * n + x := by
  have hb : b = xm / (β * ∑ s, pcm s * ucsm s) := by
    rw [hxm, mul_right_comm, mul_div_cancel_left₀ _ hE]
  have e : β * ∑ s, pc s * ucs s * bn = x := by
    rw [hx, ← Finset.sum_mul]; ring
  rw [mul_div_assoc, ← hb]
  linear_combination h203 + e

/-- **(20.3.8)** (LS, p. 866): with feasibility `c = n − g`, (20.3.5) is the implementability
constraint `u_c(s)x₋/(β∑Π(s̃|s₋)u_c(s̃)) = u_c(s)(n(s) − g(s)) − u_ℓ(s)n(s) + x(s)`. -/
theorem eq_20_3_8 {β uc ul c n g b bn xm x : ℝ} {pc ucs pcm ucsm : S → ℝ}
    (hE : β * ∑ s, pcm s * ucsm s ≠ 0) (hxm : xm = β * b * ∑ s, pcm s * ucsm s)
    (h203 : uc * b + ul * n = uc * c + β * ∑ s, pc s * ucs s * bn)
    (hx : x = β * bn * ∑ s, pc s * ucs s) (hfeas : c = n - g) :
    uc * xm / (β * ∑ s, pcm s * ucsm s) = uc * (n - g) - ul * n + x := by
  rw [← hfeas]
  exact eq_20_3_5 hE hxm h203 hx

/-- **(20.3.6)** (LS, p. 866): (20.3.2) rearranged,
`b = c − (u_ℓ/u_c)n + β(∑Π u_c′)bₙ/u_c`. -/
theorem eq_20_3_6 {β uc ul c n τ R b bn : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0) (hR : R ≠ 0)
    (h201 : b + (1 - τ) * n = c + bn / R) (heul : uc = β * R * ∑ s, pc s * ucs s)
    (hl : (1 - τ) * uc = ul) :
    b = c - ul / uc * n + β * (∑ s, pc s * ucs s) * bn / uc := by
  have := eq_20_3_2 huc hR h201 heul hl
  linarith

omit [Fintype S] in
/-- LS, p. 866, the measurability constraints: if (20.3.6) holds at every successor `s` of
`sₜ₋₁` with the same debt `bₜ(sᵗ⁻¹)`, the right side of (20.3.6), each of whose terms is
`sᵗ`-measurable, takes the same value at all successors. -/
theorem ar_measurability {b : ℝ} {rhs : S → ℝ} (h : ∀ s, b = rhs s) (s1 s2 : S) :
    rhs s1 = rhs s2 :=
  (h s1).symm.trans (h s2)

/-- The right side of the AMSS continuation Bellman equation (20.3.7) at `s₋` for the plan
`(n(s), x(s))_{s∈S}`: `∑ Π(s|s₋)[ret(n(s), s) + βV(x(s), s)]`. -/
noncomputable def arObj (β : ℝ) (P : S → S → ℝ) (ret V : ℝ → S → ℝ) (sm : S) (n x : S → ℝ) :
    ℝ :=
  ∑ s, P sm s * (ret (n s) s + β * V (x s) s)

/-- The constraints (20.3.8) for the plan `(n, x)` at `(x₋, s₋)`, with `ucf n s = u_c(s)` and
`imp n s = u_c(n − g) − u_ℓ n`, and the choice sets `N`, `D`. -/
def arFeasible (β : ℝ) (P : S → S → ℝ) (imp ucf : ℝ → S → ℝ) (D N : S → Set ℝ) (sm : S)
    (xm : ℝ) (n x : S → ℝ) : Prop :=
  (∀ s, n s ∈ N s) ∧ (∀ s, x s ∈ D s) ∧
    ∀ s, ucf (n s) s * xm / (β * ∑ s', P sm s' * ucf (n s') s') = imp (n s) s + x s

/-- The AMSS continuation Bellman inequality, half of (20.3.7)–(20.3.8): `V(x₋, s₋)` bounds the
right side over every feasible plan. -/
def arUB (β : ℝ) (P : S → S → ℝ) (ret imp ucf V : ℝ → S → ℝ) (D N : S → Set ℝ) : Prop :=
  ∀ sm xm (n x : S → ℝ), arFeasible β P imp ucf D N sm xm n x → arObj β P ret V sm n x ≤ V xm sm

/-- The plan `(n, x)` is feasible at `(x₋, s₋)` and attains `V(x₋, s₋)` in (20.3.7). -/
def arAttains (β : ℝ) (P : S → S → ℝ) (ret imp ucf V : ℝ → S → ℝ) (D N : S → Set ℝ) (sm : S)
    (xm : ℝ) (n x : S → ℝ) : Prop :=
  arFeasible β P imp ucf D N sm xm n x ∧ arObj β P ret V sm n x = V xm sm

/-- The time-0 Bellman inequality (20.3.9)–(20.3.10): `W(b₀, s₀)` bounds
`ret(n₀, s₀) + βV(x₀, s₀)` over `n₀ ∈ N(s₀)`, `x₀ ∈ D(s₀)` with
`u_c(s₀)b₀ = imp(n₀, s₀) + x₀`. -/
def arTime0UB (β : ℝ) (ret imp ucf V W : ℝ → S → ℝ) (D N : S → Set ℝ) : Prop :=
  ∀ s0 b0 n0 x0, n0 ∈ N s0 → x0 ∈ D s0 → ucf n0 s0 * b0 = imp n0 s0 + x0 →
    ret n0 s0 + β * V x0 s0 ≤ W b0 s0

/-- The twisted transition matrix `Π̌(s|s₋) = Π(s|s₋)u_c(s)/∑Π(s̃|s₋)u_c(s̃)` of (20.3.13). -/
noncomputable def arTwist (P : S → S → ℝ) (uc : S → ℝ) (sm s : S) : ℝ :=
  P sm s * uc s / ∑ s', P sm s' * uc s'

/-- LS, p. 867, footnote 4: with `Π ≥ 0` and `u_c > 0`, the twisted probabilities are
nonnegative. -/
theorem ar_twist_nonneg {P : S → S → ℝ} {uc : S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (huc : ∀ s, 0 < uc s) (sm s : S) : 0 ≤ arTwist P uc sm s :=
  div_nonneg (mul_nonneg (hP0 sm s) (huc s).le)
    (Finset.sum_nonneg fun s' _ => mul_nonneg (hP0 sm s') (huc s').le)

/-- LS, p. 867, footnote 4: with `Π` stochastic and `u_c > 0`, each row of `Π̌` sums to one, so
`Π̌` is a legitimate Markov transition matrix. -/
theorem ar_twist_sum {P : S → S → ℝ} {uc : S → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) (huc : ∀ s, 0 < uc s) (sm : S) :
    ∑ s, arTwist P uc sm s = 1 := by
  have hpos : 0 < ∑ s', P sm s' * uc s' := by
    obtain ⟨s1, hs1⟩ : ∃ s1, 0 < P sm s1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ s', P sm s' ≤ 0 := Finset.sum_nonpos fun s' _ => hcon s'
      linarith [hP1 sm]
    exact Finset.sum_pos' (fun s' _ => mul_nonneg (hP0 sm s') (huc s').le)
      ⟨s1, Finset.mem_univ _, mul_pos hs1 (huc s1)⟩
  simp only [arTwist]
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

/-- **(20.3.13)** (LS, p. 867): at an optimum `(n, x)` of (20.3.7) at `(x₋, s₋)`, with `D` open,
`κ = β∑Π(s̃|s₋)u_c(s̃) ≠ 0`, `V(·, s₋)` differentiable at `x₋` and `V(·, s)` differentiable at
every `x(s)`: `V_x(x₋, s₋) = ∑ Π̌(s|s₋)V_x(x(s), s)`, a martingale under the twisted kernel. The
proof perturbs `x₋` by `δ` and every `x(s)` by `u_c(s)δ/κ`, which keeps all constraints. -/
theorem eq_20_3_13 {β xm d : ℝ} {P : S → S → ℝ} {ret imp ucf V : ℝ → S → ℝ} {D N : S → Set ℝ}
    {sm : S} {n x dV : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hV : arUB β P ret imp ucf V D N)
    (hatt : arAttains β P ret imp ucf V D N sm xm n x)
    (hκ : β * ∑ s', P sm s' * ucf (n s') s' ≠ 0) (hd : HasDerivAt (fun y => V y sm) d xm)
    (hdV : ∀ s, HasDerivAt (fun y => V y s) (dV s) (x s)) :
    d = ∑ s, arTwist P (fun s => ucf (n s) s) sm s * dV s := by
  obtain ⟨⟨hn, hx, hc⟩, hval⟩ := hatt
  set κ := β * ∑ s', P sm s' * ucf (n s') s' with hκdef
  have hβ : β ≠ 0 := left_ne_zero_of_mul hκ
  have hS0 : ∑ s', P sm s' * ucf (n s') s' ≠ 0 := right_ne_zero_of_mul hκ
  set e : S → ℝ := fun s => ucf (n s) s / κ with he
  have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s, x s + δ * e s ∈ D s := by
    refine Filter.eventually_all.2 fun s => ?_
    have hcont : Continuous fun δ : ℝ => x s + δ * e s := by fun_prop
    have h0 : (fun δ : ℝ => x s + δ * e s) 0 ∈ D s := by simpa using hx s
    exact hcont.continuousAt.preimage_mem_nhds ((hD s).mem_nhds h0)
  set f : ℝ → ℝ := fun δ => V (xm + δ) sm - arObj β P ret V sm n (fun s => x s + δ * e s)
    with hf
  have hmin : IsLocalMin f 0 := by
    have hf0 : f 0 = 0 := by
      simp only [hf, zero_mul, add_zero]
      rw [← hval]
      simp [arObj]
    filter_upwards [hin] with δ hδ
    rw [hf0]
    have hfeas : arFeasible β P imp ucf D N sm (xm + δ) n (fun s => x s + δ * e s) := by
      refine ⟨hn, hδ, fun s => ?_⟩
      have h1 := hc s
      change ucf (n s) s * (xm + δ) / κ = imp (n s) s + (x s + δ * e s)
      simp only [he]
      rw [mul_add, add_div, h1]
      ring
    have := hV sm (xm + δ) n _ hfeas
    simp only [hf]
    linarith
  have hterm : ∀ s ∈ Finset.univ, HasDerivAt
      (fun δ => P sm s * (ret (n s) s + β * V (x s + δ * e s) s))
      (P sm s * (β * (dV s * e s))) 0 := by
    intro s _
    have hin' : HasDerivAt (fun δ : ℝ => x s + δ * e s) (e s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e s)).const_add (x s)
    have hV' : HasDerivAt (fun y => V y s) (dV s) (x s + 0 * e s) := by
      simpa using hdV s
    exact (((hV'.comp (0 : ℝ) hin').const_mul β).const_add (ret (n s) s)).const_mul (P sm s)
  have hobj := HasDerivAt.fun_sum hterm
  have hM : HasDerivAt (fun δ => V (xm + δ) sm) d 0 :=
    HasDerivAt.comp_const_add xm 0 (f := fun y => V y sm) (by simpa using hd)
  have hder := hmin.hasDerivAt_eq_zero (hM.sub hobj)
  have e2 : ∀ s, P sm s * (β * (dV s * e s)) = arTwist P (fun s => ucf (n s) s) sm s * dV s := by
    intro s
    simp only [he, arTwist, hκdef]
    field_simp
  simp only [e2] at hder
  linarith

/-- **(20.3.11)–(20.3.12)** (LS, p. 867): with the multipliers `μ(s) = −βV_x(x(s), s)` of the
first-order condition (20.3.11), the envelope condition is
`V_x(x₋, s₋) = −∑ Π(s|s₋)μ(s)u_c(s)/(β∑Π(s̃|s₋)u_c(s̃))`. -/
theorem eq_20_3_12 {β xm d : ℝ} {P : S → S → ℝ} {ret imp ucf V : ℝ → S → ℝ} {D N : S → Set ℝ}
    {sm : S} {n x dV : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hV : arUB β P ret imp ucf V D N)
    (hatt : arAttains β P ret imp ucf V D N sm xm n x)
    (hκ : β * ∑ s', P sm s' * ucf (n s') s' ≠ 0) (hd : HasDerivAt (fun y => V y sm) d xm)
    (hdV : ∀ s, HasDerivAt (fun y => V y s) (dV s) (x s)) :
    d = -∑ s, P sm s * (-β * dV s) *
      (ucf (n s) s / (β * ∑ s', P sm s' * ucf (n s') s')) := by
  rw [eq_20_3_13 hD hV hatt hκ hd hdV, ← Finset.sum_neg_distrib]
  have hβ : β ≠ 0 := left_ne_zero_of_mul hκ
  have hS0 : ∑ s', P sm s' * ucf (n s') s' ≠ 0 := right_ne_zero_of_mul hκ
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [arTwist]
  field_simp

/-- LS, p. 868, the labour first-order condition with quasi-linear preferences in abstract
form: with `u_c ≡ 1` (so `κ = β`), at an optimum of (20.3.7), for a successor `s₁` with
`Π(s₁|s₋) > 0`, `ret′ + μ(s₁)imp′ = 0` with `μ(s₁) = −βV_x(x(s₁), s₁)` (perturb `n(s₁)` and
compensate with `x(s₁)`). -/
theorem ar_foc_n_ql {β xm r' k d1 : ℝ} {P : S → S → ℝ} {ret imp V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {sm s1 : S} {n x : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hN : ∀ s, IsOpen (N s))
    (hV : arUB β P ret imp (fun _ _ => 1) V D N)
    (hatt : arAttains β P ret imp (fun _ _ => 1) V D N sm xm n x) (hP : 0 < P sm s1)
    (hr : HasDerivAt (fun m => ret m s1) r' (n s1)) (hk : HasDerivAt (fun m => imp m s1) k (n s1))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x s1)) : r' + (-β * d1) * k = 0 := by
  classical
  obtain ⟨⟨hn, hx, hc⟩, hval⟩ := hatt
  set a : ℝ → ℝ := fun ε => -(imp (n s1 + ε) s1 - imp (n s1) s1) with ha
  have hk0 : HasDerivAt (fun ε => imp (n s1 + ε) s1) k 0 :=
    HasDerivAt.comp_const_add (n s1) 0 (f := fun m => imp m s1) (by simpa using hk)
  have hadiff : HasDerivAt a (-k) 0 := (hk0.sub_const (imp (n s1) s1)).neg
  have ha0 : a 0 = 0 := by simp [ha]
  set ne : ℝ → S → ℝ := fun ε s => n s + (if s = s1 then ε else 0) with hne
  set xe : ℝ → S → ℝ := fun ε s => x s + (if s = s1 then a ε else 0) with hxe
  have hin : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ s, ne ε s ∈ N s) ∧ ∀ s, xe ε s ∈ D s := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun s => ?_)
      (Filter.eventually_all.2 fun s => ?_)
    · have hcont : ContinuousAt (fun ε => ne ε s) 0 := by
        simp only [hne]
        by_cases h : s = s1
        · simp only [h, ↓reduceIte]; fun_prop
        · simp only [h, ↓reduceIte, add_zero]; exact continuousAt_const
      have h0 : ne 0 s ∈ N s := by simpa [hne] using hn s
      exact hcont.preimage_mem_nhds ((hN s).mem_nhds h0)
    · have hcont : ContinuousAt (fun ε => xe ε s) 0 := by
        simp only [hxe]
        by_cases h : s = s1
        · simp only [h, ↓reduceIte]
          exact continuousAt_const.add hadiff.continuousAt
        · simp only [h, ↓reduceIte, add_zero]; exact continuousAt_const
      have h0 : xe 0 s ∈ D s := by simpa [hxe, ha0] using hx s
      exact hcont.preimage_mem_nhds ((hD s).mem_nhds h0)
  set f : ℝ → ℝ := fun ε => arObj β P ret V sm (ne ε) (xe ε) with hf
  have hmax : IsLocalMax f 0 := by
    have hf0 : f 0 = V xm sm := by
      simp only [hf, hne, hxe, ha0, ite_self, add_zero]
      exact hval
    filter_upwards [hin] with ε ⟨hnε, hxε⟩
    rw [hf0]
    refine hV sm xm (ne ε) (xe ε) ⟨hnε, hxε, fun s => ?_⟩
    have h1 := hc s
    by_cases h : s = s1
    · subst h
      simp only [hne, hxe, ↓reduceIte, ha] at h1 ⊢
      linarith
    · simp only [hne, hxe, h, ↓reduceIte, add_zero] at h1 ⊢
      exact h1
  have hterm : ∀ s ∈ Finset.univ, HasDerivAt
      (fun ε => P sm s * (ret (ne ε s) s + β * V (xe ε s) s))
      (if s = s1 then P sm s1 * (r' + β * (d1 * -k)) else 0) 0 := by
    intro s _
    by_cases h : s = s1
    · subst h
      simp only [hne, hxe, ↓reduceIte]
      have hr0 : HasDerivAt (fun ε => ret (n s + ε) s) r' 0 :=
        HasDerivAt.comp_const_add (n s) 0 (f := fun m => ret m s) (by simpa using hr)
      have hin' : HasDerivAt (fun ε => x s + a ε) (-k) 0 := hadiff.const_add _
      have hd1' : HasDerivAt (fun y => V y s) d1 (x s + a 0) := by
        rw [ha0, add_zero]; exact hd1
      exact (hr0.add ((hd1'.comp (0 : ℝ) hin').const_mul β)).const_mul (P sm s)
    · simp only [hne, hxe, h, ↓reduceIte, add_zero]
      exact hasDerivAt_const _ _
  have hobj := HasDerivAt.fun_sum hterm
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hobj
  have hder := hmax.hasDerivAt_eq_zero hobj
  rcases mul_eq_zero.1 hder with h | h
  · exact absurd h hP.ne'
  · linarith

/-- LS, p. 868: for `u(c, ℓ) = c + H(ℓ)` (so `u_c = 1`, `u_ℓ = H′(ℓ)`, `u_ℓℓ = H″(ℓ)`), at an
optimum of (20.3.7) with `Π(s₁|s₋) > 0` and `μ(s₁) = −βV_x(x(s₁), s₁)`:
`(1 + μ)(1 − u_ℓ) + μ n u_ℓℓ = 0` at `s₁`. -/
theorem ar_eq_ql {β xm d1 Hll : ℝ} {P : S → S → ℝ} {g : S → ℝ} {H Hl : ℝ → ℝ} {V : ℝ → S → ℝ}
    {D N : S → Set ℝ} {sm s1 : S} {n x : S → ℝ} (hD : ∀ s, IsOpen (D s)) (hN : ∀ s, IsOpen (N s))
    (hV : arUB β P (fun m s => m - g s + H (1 - m)) (fun m s => (m - g s) - Hl (1 - m) * m)
      (fun _ _ => 1) V D N)
    (hatt : arAttains β P (fun m s => m - g s + H (1 - m)) (fun m s => (m - g s) - Hl (1 - m) * m)
      (fun _ _ => 1) V D N sm xm n x) (hP : 0 < P sm s1)
    (hH : HasDerivAt H (Hl (1 - n s1)) (1 - n s1)) (hHl : HasDerivAt Hl Hll (1 - n s1))
    (hd1 : HasDerivAt (fun y => V y s1) d1 (x s1)) :
    (1 + -β * d1) * (1 - Hl (1 - n s1)) + -β * d1 * n s1 * Hll = 0 := by
  have hl : HasDerivAt (fun m : ℝ => 1 - m) (-1) (n s1) := by
    simpa using (hasDerivAt_id (n s1)).const_sub 1
  have hr : HasDerivAt (fun m => m - g s1 + H (1 - m)) (1 - Hl (1 - n s1)) (n s1) := by
    have := ((hasDerivAt_id (n s1)).sub_const (g s1)).add (hH.comp (n s1) hl)
    refine this.congr_deriv ?_
    ring
  have hk : HasDerivAt (fun m => (m - g s1) - Hl (1 - m) * m)
      (1 - Hl (1 - n s1) + n s1 * Hll) (n s1) := by
    have := ((hasDerivAt_id (n s1)).sub_const (g s1)).sub
      ((hHl.comp (n s1) hl).mul (hasDerivAt_id (n s1)))
    refine this.congr_deriv ?_
    simp only [id, Function.comp_apply]
    ring
  have := ar_foc_n_ql hD hN hV hatt hP hr hk hd1
  linear_combination this

/-- LS, p. 868: if the multipliers `μₜ → 0` and `nₜu_ℓℓ,ₜ` stays bounded, the quasi-linear
first-order condition `(1 + μ)(1 − u_ℓ) + μ n u_ℓℓ = 0` forces `u_ℓ → 1 = u_c`, so the labour tax
`τ = 1 − u_ℓ/u_c = 1 − u_ℓ` tends to zero. -/
theorem ar_tax_limit {μ ul nul : ℕ → ℝ} {B : ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hB : ∀ t, |nul t| ≤ B) (hfoc : ∀ t, (1 + μ t) * (1 - ul t) + μ t * nul t = 0) :
    Tendsto (fun t => 1 - ul t / 1) atTop (𝓝 0) := by
  have hnum : Tendsto (fun t => -(μ t * nul t)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Tendsto (fun t => |μ t| * B) atTop (𝓝 0) := by
      simpa using (hμ.abs).mul_const B
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hl
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
  have hden : Tendsto (fun t => 1 + μ t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hμ
  have hq := hnum.div hden one_ne_zero
  rw [zero_div] at hq
  have hev : ∀ᶠ t in atTop, 1 + μ t ≠ 0 :=
    hden.eventually (isOpen_ne.mem_nhds one_ne_zero)
  refine hq.congr' ?_
  filter_upwards [hev] with t ht
  simp only [Pi.div_apply, div_one]
  rw [div_eq_iff ht]
  linear_combination -(hfoc t)

end LS.RamseyRevisited
