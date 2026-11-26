/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.Basic

/-!
# The natural debt limit and Proposition 1 (Ricardian equivalence)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.2 and §10.3,
pp. 382–385.

A household plan `(c, b)` is feasible under the natural debt limit when `b₀` is the given initial
asset, `c ≥ 0`, the tax-adjusted budget (10.3.3) holds and `b_t ≥ b̃_t` (10.2.5)/(10.3.5) for every
`t`. We prove:

* `natFeasible_iff`: a consumption plan is feasible under the natural debt limit iff it is
  nonnegative and satisfies the single present-value budget `∑ R^{-t} c_t ≤ b₀ + ∑
  R^{-t}(y_t − τ_t)`
  (the inequality form of (10.3.4); "the household in effect faces a single intertemporal budget
  constraint", p. 384). Summability of the discounted consumption is part of the conclusion;
* `natConsSet_eq`: the set of feasible consumption plans depends on taxes only through their present
  value;
* **Proposition 1** (`proposition_1`): for ANY objective `U` on consumption sequences, an
  equilibrium survives a tax change with the same present value (10.3.6), with the household's
  borrowing given by (10.3.7) for `t ≥ 1` and the government's debt by (10.3.8); the adjusted plan
  satisfies the transversality condition (`proposition_1_tvc`, footnote 6).

The equilibrium definition (p. 384) requires the government policy to satisfy (10.3.1); we also
require the no-Ponzi condition under which the text solves (10.3.1) forward to (10.3.2). Without it
(10.3.8) need not start at the given `B₀` (`govBudget_ponzi`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- A household plan `(c, b)` feasible under the natural debt limit (LS, (10.3.3), (10.3.5)):
initial assets `b₀`, nonnegative consumption, the budget `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t`
and `b_t ≥ b̃_t` for all `t`. -/
def NatFeasible (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  b 0 = b0 ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, c t + R⁻¹ * b (t + 1) ≤ y t - τ t + b t) ∧
    ∀ t, natDebtLimit R y τ t ≤ b t

/-- Under the natural debt limit, every partial discounted consumption sum is bounded by initial
assets plus the present value of the net endowment. -/
theorem natural_partial_le {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NatFeasible R y τ b0 c b) (T : ℕ) :
    ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  obtain ⟨h0, -, hb, hnat⟩ := h
  have hp := partial_le hR (a := fun s => c s + τ s - y s) (b := b)
    (fun s => by linarith [hb s]) 0 T
  simp only [zero_add] at hp
  have he : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  have hlow : R⁻¹ ^ T * natDebtLimit R y τ T ≤ R⁻¹ ^ T * b T :=
    mul_le_mul_of_nonneg_left (hnat T) (pow_nonneg (inv_nonneg.2 hR.le) T)
  have htail : R⁻¹ ^ T * natDebtLimit R y τ T =
      ∑' s, R⁻¹ ^ s * (τ s - y s) - ∑ j ∈ Finset.range T, R⁻¹ ^ j * (τ j - y j) := by
    unfold natDebtLimit
    rw [fwdPV_scaled, ← he.sum_add_tsum_nat_add T]
    ring
  have hneg : ∑' s, R⁻¹ ^ s * (y s - τ s) = -∑' s, R⁻¹ ^ s * (τ s - y s) := by
    rw [← tsum_neg]
    congr 1
    funext s
    ring
  have hsplit : ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j =
      ∑ j ∈ Finset.range T, R⁻¹ ^ j * (c j + τ j - y j) -
        ∑ j ∈ Finset.range T, R⁻¹ ^ j * (τ j - y j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h0] at hp
  linarith

/-- The discounted sum of a summable sequence splits over `c + τ − y`. -/
theorem natural_pv_split {R : ℝ} (hR : R ≠ 0) {y τ c : ℕ → ℝ}
    (hc : Summable fun s => R⁻¹ ^ s * c s) (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (t : ℕ) :
    fwdPV R (fun s => c s + τ s - y s) t = fwdPV R c t + fwdPV R (fun s => τ s - y s) t := by
  have he : Summable fun s => R⁻¹ ^ s * (τ s - y s) := by
    simpa [mul_sub] using hτ.sub hy
  rw [← fwdPV_add hR hc he]
  congr 1
  funext s
  ring

/-- The household's adjusted borrowing plan of Proposition 1: `b̂₀ = b₀` and (10.3.7) for
`t ≥ 1`. -/
noncomputable def adjustedAssets (R : ℝ) (y τ c : ℕ → ℝ) (b0 : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then b0 else fwdPV R (fun s => c s + τ s - y s) t

/-- Constructing a natural-limit plan from a consumption plan satisfying the present-value
budget: `b₀` is given and `b_t = ∑ⱼ R^{-j}(c_{t+j} + τ_{t+j} − y_{t+j})` for `t ≥ 1`. -/
theorem natFeasible_of_pv {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (hc0 : ∀ t, 0 ≤ c t) (hc : Summable fun s => R⁻¹ ^ s * c s)
    (hpv : ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s)) :
    NatFeasible R y τ b0 c (adjustedAssets R y τ c b0) := by
  have hR0 : R ≠ 0 := hR.ne'
  have ha : Summable fun s => R⁻¹ ^ s * (c s + τ s - y s) := by
    simpa [mul_add, mul_sub] using (hc.add hτ).sub hy
  have hF0 : fwdPV R (fun s => c s + τ s - y s) 0 ≤ b0 := by
    have h1 : ∑' s, R⁻¹ ^ s * (y s - τ s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τ s := by
      rw [← hy.tsum_sub hτ]
      congr 1
      funext s
      ring
    have h2 : fwdPV R (fun s => c s + τ s - y s) 0 =
        ∑' s, R⁻¹ ^ s * c s + ∑' s, R⁻¹ ^ s * τ s - ∑' s, R⁻¹ ^ s * y s := by
      rw [fwdPV_zero, ← hc.tsum_add hτ, ← (hc.add hτ).tsum_sub hy]
      congr 1
      funext s
      ring
    linarith
  have hlim : ∀ t, natDebtLimit R y τ t ≤ fwdPV R (fun s => c s + τ s - y s) t := by
    intro t
    rw [natural_pv_split hR0 hc hy hτ t]
    unfold natDebtLimit
    linarith [fwdPV_nonneg hR hc0 t]
  unfold adjustedAssets
  refine ⟨by simp, hc0, fun t => ?_, fun t => ?_⟩
  · have hs := fwdPV_succ hR0 ha t
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp only [↓reduceIte]
      linarith
    · simp only [Nat.pos_iff_ne_zero.1 h, ↓reduceIte]
      linarith
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp only [↓reduceIte]
      exact (hlim 0).trans hF0
    · simp only [Nat.pos_iff_ne_zero.1 h, ↓reduceIte]
      exact hlim t

/-- LS, (10.3.4), p. 383, and p. 384: under the natural debt limit, a consumption plan is
feasible iff it is nonnegative and satisfies the single intertemporal budget constraint
`∑ R^{-t} c_t ≤ b₀ + ∑ R^{-t}(y_t − τ_t)` (with summable discounted consumption). -/
theorem natFeasible_iff {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s) :
    (∃ b, NatFeasible R y τ b0 c b) ↔ (∀ t, 0 ≤ c t) ∧ (Summable fun s => R⁻¹ ^ s * c s) ∧
      ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  constructor
  · rintro ⟨b, h⟩
    have hc0 := h.2.1
    have hnn : ∀ s, 0 ≤ R⁻¹ ^ s * c s := fun s =>
      mul_nonneg (pow_nonneg (inv_nonneg.2 hR.le) s) (hc0 s)
    have hsum := summable_of_sum_range_le hnn (natural_partial_le hR hy hτ h)
    exact ⟨hc0, hsum, hsum.tsum_le_of_sum_range_le (natural_partial_le hR hy hτ h)⟩
  · rintro ⟨hc0, hc, hpv⟩
    exact ⟨_, natFeasible_of_pv hR hy hτ hc0 hc hpv⟩

/-- LS, p. 384: "the household's budget set ... does not depend on the timing of taxes, only their
present value". -/
theorem natConsSet_eq {R : ℝ} (hR : 0 < R) {y τb τh : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτb : Summable fun s => R⁻¹ ^ s * τb s)
    (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s) :
    {c | ∃ b, NatFeasible R y τb b0 c b} = {c | ∃ b, NatFeasible R y τh b0 c b} := by
  have key : ∀ τ : ℕ → ℝ, (Summable fun s => R⁻¹ ^ s * τ s) →
      ∑' s, R⁻¹ ^ s * (y s - τ s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τ s := by
    intro τ hτ
    rw [← hy.tsum_sub hτ]
    congr 1
    funext s
    ring
  ext c
  simp only [Set.mem_ofPred_eq, natFeasible_iff hR hy hτb, natFeasible_iff hR hy hτh,
    key τb hτb, key τh hτh, hpv]

/-- An optimal household plan under the natural debt limit, for an objective `U` on consumption
sequences (LS, p. 384, condition (b) of the equilibrium definition). -/
def NatOptimal (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  NatFeasible R y τ b0 c b ∧ ∀ c' b', NatFeasible R y τ b0 c' b' → U c' ≤ U c

/-- A government policy `(g, τ, B)` from initial debt `B₀`: the budget constraint (10.3.1) and the
no-Ponzi condition `lim R^{-T} B_T = 0` (LS, p. 383). -/
def GovFeasible (R B0 : ℝ) (g τ B : ℕ → ℝ) : Prop :=
  B 0 = B0 ∧ GovBudget R g τ B ∧ Tendsto (fun T => R⁻¹ ^ T * B T) atTop (𝓝 0)

/-- **Definition** (LS, p. 384): given `(b₀, B₀)`, an equilibrium under the natural debt limit is a
household plan and a government policy such that (a) the policy satisfies the government budget
(with the no-Ponzi condition) and (b) given the taxes, the household plan is optimal. -/
def NatEquilibrium (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y : ℕ → ℝ) (b0 B0 : ℝ) (c b g τ B : ℕ → ℝ) :
    Prop :=
  GovFeasible R B0 g τ B ∧ NatOptimal U R y τ b0 c b

/-- **Proposition 1** (LS, p. 384): under the natural debt limit, let `(c̄, b̄)` and `(ḡ,
τ̄, B̄)` be
an equilibrium and let `τ̂` have the same present value as `τ̄` (10.3.6). Then `(c̄, b̂)` and
`(ḡ, τ̂, B̂)` are an equilibrium, where `b̂_t` is (10.3.7) for `t ≥ 1` and `B̂_t` is (10.3.8). This
holds for every objective `U` on consumption sequences. -/
theorem proposition_1 {U : (ℕ → ℝ) → ℝ} {R : ℝ} (hR : 0 < R) {y g τb τh c b B : ℕ → ℝ}
    {b0 B0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hg : Summable fun s => R⁻¹ ^ s * g s) (hτb : Summable fun s => R⁻¹ ^ s * τb s)
    (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (heq : NatEquilibrium U R y b0 B0 c b g τb B) :
    NatEquilibrium U R y b0 B0 c (adjustedAssets R y τh c b0) g τh
      (fwdPV R fun s => τh s - g s) := by
  have hR0 : R ≠ 0 := hR.ne'
  obtain ⟨⟨hB0, hBud, hBtvc⟩, ⟨hfeas, hopt⟩⟩ := heq
  have hset := natConsSet_eq (b0 := b0) hR hy hτb hτh hpv
  -- government
  have hgb : Summable fun s => R⁻¹ ^ s * (τb s - g s) := by
    simpa [mul_sub] using hτb.sub hg
  have hgh : Summable fun s => R⁻¹ ^ s * (τh s - g s) := by
    simpa [mul_sub] using hτh.sub hg
  have hB : B 0 = fwdPV R (fun s => τb s - g s) 0 :=
    eq_10_3_2 hR0 hgb hBud 0 (by simpa using hBtvc)
  have hgov : GovFeasible R B0 g τh (fwdPV R fun s => τh s - g s) := by
    obtain ⟨hbud, htvc⟩ := eq_10_3_2_converse hR0 hgh
    refine ⟨?_, hbud, by simpa using htvc 0⟩
    rw [← hB0, hB, fwdPV_zero, fwdPV_zero]
    simp only [mul_sub]
    rw [hτh.tsum_sub hg, hτb.tsum_sub hg, hpv]
  -- household
  have hc : c ∈ {c | ∃ b, NatFeasible R y τh b0 c b} := hset ▸ ⟨b, hfeas⟩
  obtain ⟨hc0, hcs, hcpv⟩ := (natFeasible_iff hR hy hτh).1 hc
  refine ⟨hgov, natFeasible_of_pv hR hy hτh hc0 hcs hcpv, fun c' b' h' => ?_⟩
  have h'' : c' ∈ {c | ∃ b, NatFeasible R y τb b0 c b} := hset.symm ▸ ⟨b', h'⟩
  obtain ⟨b'', hb''⟩ := h''
  exact hopt c' b'' hb''

/-- LS, p. 385 and footnote 6: the adjusted borrowing plan of Proposition 1 satisfies the
transversality condition (10.2.4) (whatever the initial plan). -/
theorem proposition_1_tvc {R : ℝ} (hR : 0 < R) {y τ c : ℕ → ℝ} {b0 : ℝ} :
    Tendsto (fun T => R⁻¹ ^ T * adjustedAssets R y τ c b0 T) atTop (𝓝 0) := by
  refine (by simpa using fwdPV_tvc hR.ne' (fun s => c s + τ s - y s) 0 :
    Tendsto (fun T => R⁻¹ ^ T * fwdPV R (fun s => c s + τ s - y s) T) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  simp [adjustedAssets, hT]

end LS.RicardianEquivalence
