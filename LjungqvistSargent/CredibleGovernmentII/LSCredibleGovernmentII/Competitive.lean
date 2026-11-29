/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentII.Setting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Competitive equilibria, the set `Ω` and the operator `B`

LS, §§25.2.4, 25.3.3, 25.4–25.6.1, pp. 1063, 1066, 1069–1075.

A competitive equilibrium (§25.6, p. 1072) is a sequence `s t = (m_t, h_t, x_t) ∈ E` satisfying
(25.2.4) and the Euler inequality (25.2.6) (`Economy.CE`); by (25.3.1) this is
`Feas (s t) (θ(s (t + 1)))` for all `t` (`ce_iff`). `Ω` is the set of first-period `θ`'s of
competitive equilibria and `Γ(θ)` the competitive equilibria starting from `θ`.

Proved:
* `CE` is nonempty (`ce_nonempty`, with `m = 0`), and has a constant-money equilibrium with
  `h_t = 1` and interior constant real balances `v′(m) = (1 − β) u′(f(0))`
  (`ce_constant_interior`, LS p. 1072); `CE` is compact in the product topology
  (`ce_isCompact`).
* **Proposition** (p. 1072): a continuation of a competitive equilibrium is one (`ce_shift`).
* `Ω` is a nonempty compact subset of `ℝ₊` (`ce_omega_isCompact`, `ce_omega_nonempty`,
  `ce_omega_nonneg`); `Γ(θ)` is compact and nonempty iff `θ ∈ Ω` (`ce_gamma_isCompact`,
  `ce_gamma_nonempty_iff`).
* The operator `B` (p. 1074): monotone (`ce_B_mono`); **self-generation** `Q ⊆ B(Q) ⇒ B(Q) ⊆ Ω`
  (`ce_B_selfGeneration`, for every `Q`, bounded or not); **factorization** `Ω = B(Ω)`
  (`ce_B_factorization`); `Ω` is the largest fixed point (`ce_omega_largest`); `B` preserves
  compactness (`ce_B_isCompact`); the algorithm of §25.3.3: from a compact `Ω₀ ⊇ Ω` with
  `B(Ω₀) ⊆ Ω₀` (for example `θ(E)`, `ce_B_start`) the iterates decrease to `Ω`
  (`ce_B_iterate`).
* §25.6.1: `CE_π` and `CE_π⁰` are nonempty and compact (`ce_CEpi_isCompact`,
  `ce_CEpi0_isCompact`, `ce_CEpi_nonempty`), `CE_π⁰` is LS's set (`ce_CEpi0_eq`), and the
  **Remark** with its bracket corrected (`remark_25_6_1`).

Departure: compactness uses `Economy.Regular` (continuity of `m v′(m)` rather than of `v′`).
-/

namespace LS.CredibleGovernmentII

/-- Prepend `a` to the sequence `s`. -/
def ccons {α : Type*} (a : α) (s : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => s n

namespace Economy

variable (e : Economy)

/-- **Definition: CE** (LS, p. 1072): sequences `(m_t, h_t, x_t) ∈ E` satisfying (25.2.4) and the
Euler inequality (25.2.6), `m_t [u′(f(x_t)) − v′(m_t)] ≤ β u′(f(x_{t+1})) m_{t+1} h_{t+1}`, with
equality if `m_t < m̄` (output (25.2.5) is built into `f`). -/
def CE : Set (ℕ → ℝ × ℝ × ℝ) :=
  {s | ∀ t, s t ∈ e.ESet ∧ Budget (s t) ∧
    e.Euler (s t) (e.up (e.f (s (t + 1)).2.2) * (s (t + 1)).1 * (s (t + 1)).2.1)}

/-- The set `Ω` (LS, p. 1073): first-period `θ₀ = u′(f(x₀)) (m₀ + x₀)` of competitive
equilibria. -/
def Omega : Set ℝ := (fun s => e.theta (s 0)) '' e.CE

/-- **Definition** `Γ(θ)` (LS, p. 1073): the competitive equilibria with first-period `θ`. -/
def Gamma (θ : ℝ) : Set (ℕ → ℝ × ℝ × ℝ) := {s | s ∈ e.CE ∧ e.theta (s 0) = θ}

/-- The operator `B` (LS, p. 1074): `B(Q)` is the set of `θ` for which some `(m, h, x) ∈ E` and
`θ′ ∈ Q` satisfy (25.6.3)–(25.6.5). -/
def B (Q : Set ℝ) : Set ℝ := {θ | ∃ a θ', θ' ∈ Q ∧ e.Feas a θ' ∧ θ = e.theta a}

/-- `CE_π` (LS, p. 1074): the money growth sequences of competitive equilibria. -/
def CEpi : Set (ℕ → ℝ) := (fun s t => (s t).2.1) '' e.CE

/-- `CE_π⁰` (LS, p. 1075): first-period money growth rates of competitive equilibria. -/
def CEpi0 : Set ℝ := (fun s => (s 0).2.1) '' e.CE

end Economy

variable {e : Economy}

/-- LS, (25.2.6) ⇔ (25.2.8) with (25.3.1), pp. 1062–1063: `s` is a competitive equilibrium iff
`Feas (s t) (θ(s (t + 1)))` for every `t`. -/
theorem ce_iff {s : ℕ → ℝ × ℝ × ℝ} : s ∈ e.CE ↔ ∀ t, e.Feas (s t) (e.theta (s (t + 1))) := by
  constructor
  · intro h t
    obtain ⟨hE, hb, he⟩ := h t
    obtain ⟨-, hb', -⟩ := h (t + 1)
    refine ⟨hE, hb, ?_⟩
    rw [← eq_25_3_1 e hb']
    exact he
  · intro h t
    obtain ⟨hE, hb, he⟩ := h t
    obtain ⟨-, hb', -⟩ := h (t + 1)
    refine ⟨hE, hb, ?_⟩
    rw [eq_25_3_1 e hb']
    exact he

/-- **Proposition** (LS, p. 1072): a continuation of a competitive equilibrium is a competitive
equilibrium: `s ∈ CE ⇒ (s_{t+k})_t ∈ CE` for every `k`. -/
theorem ce_shift {s : ℕ → ℝ × ℝ × ℝ} (hs : s ∈ e.CE) (k : ℕ) : (fun t => s (t + k)) ∈ e.CE := by
  intro t
  have h := hs (t + k)
  rw [show t + k + 1 = t + 1 + k by omega] at h
  exact h

/-- A competitive equilibrium is a first-period outcome followed by a continuation competitive
equilibrium: if `Feas a (θ(s 0))` and `s ∈ CE` then `a` prepended to `s` is in `CE`. -/
theorem ce_cons {a : ℝ × ℝ × ℝ} {s : ℕ → ℝ × ℝ × ℝ} (ha : e.Feas a (e.theta (s 0)))
    (hs : s ∈ e.CE) : ccons a s ∈ e.CE := by
  rw [ce_iff] at hs ⊢
  intro t
  cases t with
  | zero => exact ha
  | succ n => exact hs n

/-- LS, p. 1072: `CE` is nonempty: `(m, h, x) = (0, 1, 0)` in every period is a competitive
equilibrium (for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ce_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (fun _ => ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ∈ e.CE := by
  rw [ce_iff]
  intro t
  have hE : ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ e.ESet :=
    ⟨⟨le_rfl, hm⟩, ⟨hlo, hhi⟩, ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨hE, ?_, ?_, fun _ => ?_⟩
  · simp [Budget]
  · simp [Economy.lhs, Economy.theta]
  · simp [Economy.lhs, Economy.theta]

/-- LS, p. 1072: a competitive equilibrium with a constant money supply (`h_t = 1`), constant
price level and constant interior real balances `0 < m < m̄`, `v′(m) = (1 − β) u′(f(0))`.
Hypotheses: Chang's satiation level `m_f ≤ m̄` with `v′(m_f) = 0`, the Inada condition
`v′(m) → ∞` as `m → 0⁺`, continuity of `v′` on `(0, m_f]`, `u′(f(0)) > 0`, `0 < β < 1` and
`1 ∈ Π`. -/
theorem ce_constant_interior (hβ0 : 0 < e.β) (hβ1 : e.β < 1) (hlo : e.plo ≤ 1)
    (hhi : 1 ≤ e.phi) {mf : ℝ} (hmf0 : 0 < mf) (hmf : mf ≤ e.mbar) (hvmf : e.vp mf = 0)
    (hcont : ContinuousOn e.vp (Set.Ioc 0 mf))
    (hinada : Filter.Tendsto e.vp (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hu0 : 0 < e.up (e.f 0)) :
    ∃ m, 0 < m ∧ m < e.mbar ∧ e.vp m = (1 - e.β) * e.up (e.f 0) ∧
      (fun _ => (m, (1 : ℝ), (0 : ℝ))) ∈ e.CE := by
  set c := (1 - e.β) * e.up (e.f 0) with hc
  have hc0 : 0 < c := mul_pos (by linarith) hu0
  obtain ⟨m0, hm0c, hm0I⟩ := ((hinada.eventually (Filter.eventually_gt_atTop c)).and
    (Ioo_mem_nhdsGT hmf0)).exists
  obtain ⟨hm00, hm0f⟩ := hm0I
  obtain ⟨m, ⟨hmlo, hmhi⟩, hmv⟩ := intermediate_value_Icc' hm0f.le
    (hcont.mono fun y hy => ⟨lt_of_lt_of_le hm00 hy.1, hy.2⟩) ⟨by rw [hvmf]; exact hc0.le,
      hm0c.le⟩
  have hm0 : 0 < m := lt_of_lt_of_le hm00 hmlo
  have hmne : m ≠ mf := by
    rintro rfl; rw [hvmf] at hmv; linarith
  have hmlt : m < e.mbar := lt_of_lt_of_le (lt_of_le_of_ne hmhi hmne) hmf
  refine ⟨m, hm0, hmlt, hmv, ?_⟩
  rw [ce_iff]
  intro t
  have hE : (m, (1 : ℝ), (0 : ℝ)) ∈ e.ESet :=
    ⟨⟨hm0.le, hmlt.le⟩, ⟨hlo, hhi⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have heq : e.lhs (m, 1, 0) = e.β * e.theta (m, 1, 0) := by
    simp only [Economy.lhs, Economy.theta, add_zero]
    rw [hmv, hc]; ring
  exact ⟨hE, by simp [Budget], heq.le, fun _ => heq⟩

/-- `E` is compact. -/
theorem ce_ESet_isCompact : IsCompact e.ESet :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- `θ` is continuous on `E` (given `Regular`). -/
theorem ce_theta_continuousOn (hreg : e.Regular) : ContinuousOn e.theta e.ESet := by
  have h1 : ContinuousOn (fun a : ℝ × ℝ × ℝ => e.up (e.f a.2.2)) e.ESet :=
    hreg.1.comp continuous_snd.snd.continuousOn fun a ha => ha.2.2
  exact h1.mul (by fun_prop)

/-- The period return `u(f(x)) + v(m)` is continuous on `E` (given `Regular`). -/
theorem ce_ret_continuousOn (hreg : e.Regular) : ContinuousOn e.ret e.ESet :=
  (hreg.2.2.1.comp continuous_snd.snd.continuousOn fun _ ha => ha.2.2).add
    (hreg.2.2.2.comp continuous_fst.continuousOn fun _ ha => ha.1)

/-- The Euler left side `m [u′(f(x)) − v′(m)]` is continuous on `E` (given `Regular`). -/
theorem ce_lhs_continuousOn (hreg : e.Regular) : ContinuousOn e.lhs e.ESet := by
  have h1 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.1 * e.up (e.f a.2.2)) e.ESet :=
    continuous_fst.continuousOn.mul (hreg.1.comp continuous_snd.snd.continuousOn
      fun a ha => ha.2.2)
  have h2 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.1 * e.vp a.1) e.ESet :=
    hreg.2.1.comp continuous_fst.continuousOn fun a ha => ha.1
  have : e.lhs = fun a => a.1 * e.up (e.f a.2.2) - a.1 * e.vp a.1 := by
    funext a; simp only [Economy.lhs]; ring
  rw [this]
  exact h1.sub h2

/-- The one-period feasibility relation `{(a, θ′) | Feas a θ′}` is closed (given `Regular`):
the complementary-slackness condition "`=` if `m < m̄`" is the closed condition
`m̄ ≤ m ∨ (Euler residual) = 0`. -/
theorem ce_feas_isClosed (hreg : e.Regular) :
    IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2} := by
  set K : Set ((ℝ × ℝ × ℝ) × ℝ) := e.ESet ×ˢ Set.univ with hK
  have hKc : IsClosed K := ce_ESet_isCompact.isClosed.prod isClosed_univ
  set G : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun p => e.lhs p.1 - e.β * p.2 with hG
  have hGc : ContinuousOn G K :=
    ((ce_lhs_continuousOn hreg).comp continuous_fst.continuousOn fun p hp => hp.1).sub
      (by fun_prop)
  have h1 : IsClosed (K ∩ G ⁻¹' Set.Iic 0) := hGc.preimage_isClosed_of_isClosed hKc isClosed_Iic
  have h2 : IsClosed (K ∩ G ⁻¹' {0}) :=
    hGc.preimage_isClosed_of_isClosed hKc isClosed_singleton
  have h3 : IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | Budget p.1} := by
    unfold Budget; exact isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.mbar ≤ p.1.1} :=
    isClosed_le continuous_const (by fun_prop)
  convert (h1.inter h3).inter (h4.union h2) using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
    Set.mem_union, Set.mem_singleton_iff, hK, Set.mem_prod, Set.mem_univ, and_true, hG]
  constructor
  · rintro ⟨hE, hb, hle, hsl⟩
    refine ⟨⟨⟨hE, by linarith⟩, hb⟩, ?_⟩
    by_cases hm : p.1.1 < e.mbar
    · exact Or.inr ⟨hE, by rw [hsl hm]; ring⟩
    · exact Or.inl (not_lt.mp hm)
  · rintro ⟨⟨⟨hE, hle⟩, hb⟩, h⟩
    refine ⟨hE, hb, by linarith, fun hm => ?_⟩
    rcases h with h | ⟨-, h⟩
    · exact absurd hm (not_lt.mpr h)
    · linarith

/-- Competitive equilibria take values in `E`. -/
theorem ce_subset_pi : e.CE ⊆ Set.univ.pi fun _ => e.ESet :=
  fun _ hs t _ => (hs t).1

/-- `CE` is closed in the product topology (given `Regular`). -/
theorem ce_isClosed (hreg : e.Regular) : IsClosed e.CE := by
  have hF := ce_feas_isClosed hreg
  have hset : e.CE = ⋂ t : ℕ, ({s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} ∩
      (fun s : ℕ → ℝ × ℝ × ℝ => (s t, e.theta (s (t + 1)))) ⁻¹'
        {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2}) := by
    ext s
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hs t
      exact ⟨(hs (t + 1)).1, ce_iff.1 hs t⟩
    · intro h
      exact ce_iff.2 fun t => (h t).2
  rw [hset]
  refine isClosed_iInter fun t => ?_
  have hA : IsClosed {s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} :=
    ce_ESet_isCompact.isClosed.preimage (continuous_apply (t + 1))
  have hφ : ContinuousOn (fun s : ℕ → ℝ × ℝ × ℝ => (s t, e.theta (s (t + 1))))
      {s : ℕ → ℝ × ℝ × ℝ | s (t + 1) ∈ e.ESet} :=
    (continuous_apply t).continuousOn.prodMk
      ((ce_theta_continuousOn hreg).comp (continuous_apply (t + 1)).continuousOn fun s hs => hs)
  exact hφ.preimage_isClosed_of_isClosed hA hF

/-- LS, p. 1072 ("Chang establishes that CE is also compact"): `CE` is compact in the product
topology on `E^ℕ` (given `Regular`). -/
theorem ce_isCompact (hreg : e.Regular) : IsCompact e.CE :=
  (isCompact_univ_pi fun _ => ce_ESet_isCompact).of_isClosed_subset (ce_isClosed hreg)
    ce_subset_pi

/-- `s ↦ θ(s 0)` is continuous on `CE`. -/
theorem ce_theta0_continuousOn (hreg : e.Regular) :
    ContinuousOn (fun s : ℕ → ℝ × ℝ × ℝ => e.theta (s 0)) e.CE :=
  (ce_theta_continuousOn hreg).comp (continuous_apply 0).continuousOn fun _ hs => (hs 0).1

/-- LS, p. 1073: `Ω` is compact (given `Regular`). -/
theorem ce_omega_isCompact (hreg : e.Regular) : IsCompact e.Omega :=
  (ce_isCompact hreg).image_of_continuousOn (ce_theta0_continuousOn hreg)

/-- LS, p. 1073: `Ω` is nonempty (`0 ∈ Ω`, for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ce_omega_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (0 : ℝ) ∈ e.Omega :=
  ⟨_, ce_nonempty hlo hhi hm, by simp [Economy.theta]⟩

/-- LS, p. 1073: `Ω ⊆ ℝ₊`, when `u′ ≥ 0` on `f(X)` and `π̲ ≥ 0`
(`θ = u′(f(x)) m h ≥ 0` by (25.3.1)). -/
theorem ce_omega_nonneg (hup : ∀ x ∈ e.XSet, 0 ≤ e.up (e.f x)) (hlo : 0 ≤ e.plo) :
    ∀ θ ∈ e.Omega, 0 ≤ θ := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨⟨⟨hm0, -⟩, ⟨hh0, -⟩, hx⟩, hb, -⟩ := hs 0
  change 0 ≤ e.theta (s 0)
  rw [← eq_25_3_1 e hb]
  exact mul_nonneg (mul_nonneg (hup _ hx) hm0) (le_trans hlo hh0)

/-- `θ ∈ Ω` iff `Γ(θ)` is nonempty. -/
theorem ce_gamma_nonempty_iff (θ : ℝ) : (e.Gamma θ).Nonempty ↔ θ ∈ e.Omega := by
  constructor
  · rintro ⟨s, hs, hθ⟩; exact ⟨s, hs, hθ⟩
  · rintro ⟨s, hs, hθ⟩; exact ⟨s, hs, hθ⟩

/-- `Γ(θ)` is compact (given `Regular`). -/
theorem ce_gamma_isCompact (hreg : e.Regular) (θ : ℝ) : IsCompact (e.Gamma θ) := by
  have h : IsClosed (e.CE ∩ (fun s : ℕ → ℝ × ℝ × ℝ => e.theta (s 0)) ⁻¹' {θ}) :=
    (ce_theta0_continuousOn hreg).preimage_isClosed_of_isClosed (ce_isClosed hreg)
      isClosed_singleton
  exact (ce_isCompact hreg).of_isClosed_subset h fun s hs => hs.1

/-- **Monotonicity of `B`** (LS, p. 1074). -/
theorem ce_B_mono : Monotone e.B := by
  rintro Q Q' hQ _ ⟨a, θ', hθ', hF, rfl⟩
  exact ⟨a, θ', hQ hθ', hF, rfl⟩

/-- **Proposition (i), self-generation** (LS, p. 1074): `Q ⊆ B(Q)` implies `B(Q) ⊆ Ω`. No
boundedness of `Q` is needed: a competitive equilibrium is built by choosing, for each
`θ ∈ Q`, a first-period outcome and a continuation `θ′ ∈ Q`. -/
theorem ce_B_selfGeneration {Q : Set ℝ} (hQ : Q ⊆ e.B Q) : e.B Q ⊆ e.Omega := by
  classical
  have hQ' : ∀ θ ∈ Q, ∃ a θ', θ' ∈ Q ∧ e.Feas a θ' ∧ θ = e.theta a := hQ
  choose! act next hmem hfeas hth using hQ'
  rintro θ ⟨a0, θ1, hθ1, hF0, rfl⟩
  have hmaps : Set.MapsTo next Q Q := fun y hy => hmem y hy
  set s : ℕ → ℝ × ℝ × ℝ := ccons a0 (fun n => act (next^[n] θ1)) with hsdef
  refine ⟨s, ce_iff.2 fun t => ?_, rfl⟩
  cases t with
  | zero =>
    have : e.theta (s 1) = θ1 := by
      simp only [hsdef, ccons, Function.iterate_zero, id_eq]
      exact (hth θ1 hθ1).symm
    rw [this]
    exact hF0
  | succ n =>
    have hy : next^[n] θ1 ∈ Q := hmaps.iterate n hθ1
    have hy' : next^[n + 1] θ1 ∈ Q := hmaps.iterate (n + 1) hθ1
    have h1 : s (n + 1) = act (next^[n] θ1) := rfl
    have h2 : e.theta (s (n + 1 + 1)) = next (next^[n] θ1) := by
      have : s (n + 1 + 1) = act (next^[n + 1] θ1) := rfl
      rw [this, ← hth _ hy', Function.iterate_succ_apply']
    rw [h1, h2]
    exact hfeas _ hy

/-- LS, p. 1074: `Ω ⊆ B(Ω)` (every competitive equilibrium factors into a first-period outcome
and a continuation competitive equilibrium). -/
theorem ce_omega_subset_B : e.Omega ⊆ e.B e.Omega := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨s 0, e.theta (s 1), ⟨fun t => s (t + 1), ce_shift hs 1, rfl⟩, ce_iff.1 hs 0, rfl⟩

/-- **Proposition (ii), factorization** (LS, p. 1074): `Ω = B(Ω)`. -/
theorem ce_B_factorization : e.Omega = e.B e.Omega :=
  Set.Subset.antisymm ce_omega_subset_B (ce_B_selfGeneration ce_omega_subset_B)

/-- LS, p. 1074: `Ω` is the largest fixed point of `B`: `Ω = B(Ω)` and every `Q` with
`Q ⊆ B(Q)` (in particular every fixed point) is contained in `Ω`. -/
theorem ce_omega_largest :
    e.Omega = e.B e.Omega ∧ ∀ Q : Set ℝ, Q ⊆ e.B Q → Q ⊆ e.Omega :=
  ⟨ce_B_factorization, fun _ hQ => hQ.trans (ce_B_selfGeneration hQ)⟩

/-- The feasible pairs `(a, θ′)` with `θ(a) = θ` form a closed set (given `Regular`). -/
theorem ce_feas_theta_isClosed (hreg : e.Regular) (θ : ℝ) :
    IsClosed {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2 ∧ e.theta p.1 = θ} := by
  have hK : IsClosed (e.ESet ×ˢ (Set.univ : Set ℝ)) :=
    ce_ESet_isCompact.isClosed.prod isClosed_univ
  have h2 : IsClosed (e.ESet ×ˢ (Set.univ : Set ℝ) ∩
      (fun p : (ℝ × ℝ × ℝ) × ℝ => e.theta p.1) ⁻¹' {θ}) :=
    ((ce_theta_continuousOn hreg).comp continuous_fst.continuousOn
      fun p hp => hp.1).preimage_isClosed_of_isClosed hK isClosed_singleton
  convert (ce_feas_isClosed hreg).inter h2 using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

/-- **Proposition (compactness)** (LS, p. 1074, used in §25.3.3): `B` maps compact sets to compact
sets (given `Regular`). -/
theorem ce_B_isCompact (hreg : e.Regular) {Q : Set ℝ} (hQ : IsCompact Q) :
    IsCompact (e.B Q) := by
  set T := {p : (ℝ × ℝ × ℝ) × ℝ | e.Feas p.1 p.2} ∩ (Set.univ ×ˢ Q) with hT
  have hTc : IsCompact T :=
    (ce_ESet_isCompact.prod hQ).of_isClosed_subset
      ((ce_feas_isClosed hreg).inter (isClosed_univ.prod hQ.isClosed))
      fun p hp => ⟨hp.1.1, hp.2.2⟩
  have himg : e.B Q = (fun p : (ℝ × ℝ × ℝ) × ℝ => e.theta p.1) '' T := by
    ext θ
    constructor
    · rintro ⟨a, θ', hθ', hF, rfl⟩
      exact ⟨(a, θ'), ⟨hF, Set.mem_univ _, hθ'⟩, rfl⟩
    · rintro ⟨p, ⟨hF, -, hθ'⟩, rfl⟩
      exact ⟨p.1, p.2, hθ', hF, rfl⟩
  rw [himg]
  exact hTc.image_of_continuousOn
    ((ce_theta_continuousOn hreg).comp continuous_fst.continuousOn fun p hp => hp.1.1)

/-- Nested compact sets in a Hausdorff space that are all nonempty have a common point. -/
theorem ce_nested {T : Type*} [TopologicalSpace T] [T2Space T] (K : ℕ → Set T)
    (hK : ∀ j, K (j + 1) ⊆ K j) (hc : ∀ j, IsCompact (K j)) (hne : ∀ j, (K j).Nonempty) :
    ∃ p, ∀ j, p ∈ K j := by
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK hne
    (hc 0) fun j => (hc j).isClosed
  exact ⟨p, Set.mem_iInter.1 hp⟩

/-- LS, §25.3.3, p. 1066 (the starting set): `Ω₀ = θ(E)` is compact, contains `Ω`, and
`B(Ω₀) ⊆ Ω₀` (given `Regular`). -/
theorem ce_B_start (hreg : e.Regular) :
    IsCompact (e.theta '' e.ESet) ∧ e.Omega ⊆ e.theta '' e.ESet ∧
      e.B (e.theta '' e.ESet) ⊆ e.theta '' e.ESet := by
  refine ⟨ce_ESet_isCompact.image_of_continuousOn (ce_theta_continuousOn hreg), ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨s 0, (hs 0).1, rfl⟩
  · rintro _ ⟨a, θ', -, hF, rfl⟩; exact ⟨a, hF.1, rfl⟩

/-- **The algorithm** (LS, §25.3.3, p. 1066, and p. 1074). Start from a compact `Ω₀ ⊇ Ω` with
`B(Ω₀) ⊆ Ω₀` (given `Regular`). The iterates `Ω_{j+1} = B(Ω_j)` decrease, contain `Ω`, are
compact, and `⋂_j Ω_j = Ω`. -/
theorem ce_B_iterate (hreg : e.Regular) {Q0 : Set ℝ} (hQ0 : IsCompact Q0)
    (hΩ : e.Omega ⊆ Q0) (hB : e.B Q0 ⊆ Q0) :
    (∀ j, e.B^[j + 1] Q0 ⊆ e.B^[j] Q0) ∧ (∀ j, e.Omega ⊆ e.B^[j] Q0) ∧
      (∀ j, IsCompact (e.B^[j] Q0)) ∧ ⋂ j, e.B^[j] Q0 = e.Omega := by
  have hdec : ∀ j, e.B^[j + 1] Q0 ⊆ e.B^[j] Q0 := by
    intro j
    induction j with
    | zero => simpa using hB
    | succ j ih =>
      have h := ce_B_mono (e := e) ih
      simpa only [Function.iterate_succ_apply'] using h
  have hsub : ∀ j, e.Omega ⊆ e.B^[j] Q0 := by
    intro j
    induction j with
    | zero => simpa using hΩ
    | succ j ih =>
      rw [Function.iterate_succ_apply', ce_B_factorization]
      exact ce_B_mono ih
  have hcpt : ∀ j, IsCompact (e.B^[j] Q0) := by
    intro j
    induction j with
    | zero => simpa using hQ0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ce_B_isCompact hreg ih
  refine ⟨hdec, hsub, hcpt, Set.Subset.antisymm ?_ (Set.subset_iInter hsub)⟩
  set I := ⋂ j, e.B^[j] Q0 with hI
  suffices hSG : I ⊆ e.B I from hSG.trans (ce_B_selfGeneration hSG)
  intro θ hθ
  have hθj : ∀ j, θ ∈ e.B (e.B^[j] Q0) := fun j => by
    have := Set.mem_iInter.1 hθ (j + 1)
    rwa [Function.iterate_succ_apply'] at this
  set K : ℕ → Set ((ℝ × ℝ × ℝ) × ℝ) := fun j =>
    {p | e.Feas p.1 p.2 ∧ e.theta p.1 = θ} ∩ (e.ESet ×ˢ e.B^[j] Q0) with hK
  obtain ⟨p, hp⟩ := ce_nested K
    (fun j => Set.inter_subset_inter_right _ (Set.prod_mono le_rfl (hdec j)))
    (fun j => (ce_ESet_isCompact.prod (hcpt j)).of_isClosed_subset
      ((ce_feas_theta_isClosed hreg θ).inter
        (ce_ESet_isCompact.isClosed.prod (hcpt j).isClosed)) Set.inter_subset_right)
    (fun j => by
      obtain ⟨a, θ', hθ', hF, hth⟩ := hθj j
      exact ⟨(a, θ'), ⟨hF, hth.symm⟩, hF.1, hθ'⟩)
  exact ⟨p.1, p.2, Set.mem_iInter.2 fun j => (hp j).2.2, (hp 0).1.1, (hp 0).1.2.symm⟩

/-- `CE_π` is compact (given `Regular`). LS, p. 1074. -/
theorem ce_CEpi_isCompact (hreg : e.Regular) : IsCompact e.CEpi :=
  (ce_isCompact hreg).image (continuous_pi fun t => (continuous_apply t).snd.fst)

/-- `CE_π` is nonempty (the constant sequence `h_t = 1`). LS, p. 1074. -/
theorem ce_CEpi_nonempty (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    (fun _ => (1 : ℝ)) ∈ e.CEpi :=
  ⟨_, ce_nonempty hlo hhi hm, rfl⟩

/-- Continuations of sequences in `CE_π` are in `CE_π`. -/
theorem ce_CEpi_shift {hs : ℕ → ℝ} (h : hs ∈ e.CEpi) (k : ℕ) : (fun t => hs (t + k)) ∈ e.CEpi := by
  obtain ⟨s, hsCE, rfl⟩ := h
  exact ⟨_, ce_shift hsCE k, rfl⟩

/-- Every component of a sequence in `CE_π` is in `CE_π⁰`. -/
theorem ce_CEpi_mem_CEpi0 {hs : ℕ → ℝ} (h : hs ∈ e.CEpi) (t : ℕ) : hs t ∈ e.CEpi0 := by
  obtain ⟨s, hsCE, rfl⟩ := h
  exact ⟨_, ce_shift hsCE t, by simp⟩

/-- `CE_π⁰` as LS define it (p. 1075): `{h ∈ Π | ∃ h⃗ ∈ CE_π, h = h₀}`. -/
theorem ce_CEpi0_eq : e.CEpi0 = {h | h ∈ e.HSet ∧ ∃ hs ∈ e.CEpi, hs 0 = h} := by
  ext h
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(hs 0).1.2.1, _, ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨-, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- `CE_π⁰` is compact (given `Regular`). -/
theorem ce_CEpi0_isCompact (hreg : e.Regular) : IsCompact e.CEpi0 :=
  (ce_isCompact hreg).image ((continuous_apply 0).snd.fst)

/-- `CE_π⁰ ⊆ Π`. -/
theorem ce_CEpi0_subset : e.CEpi0 ⊆ e.HSet := by
  rintro _ ⟨s, hs, rfl⟩; exact (hs 0).1.2.1

/-- **Remark** (LS, p. 1075), with the bracket corrected:
`CE_π⁰ = {h ∈ Π | ∃ (m, θ′) ∈ [0, m̄] × Ω, m [u′(f((h − 1) m)) − v′(m)] ≤ β θ′, with equality if
m < m̄}` (for `π̲ ≤ 1 ≤ π̄`). LS print `m u′[f((h − 1) m) − v′(m)]`. -/
theorem remark_25_6_1 (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) :
    e.CEpi0 = {h | h ∈ e.HSet ∧ ∃ m θ', m ∈ Set.Icc 0 e.mbar ∧ θ' ∈ e.Omega ∧
      m * (e.up (e.f ((h - 1) * m)) - e.vp m) ≤ e.β * θ' ∧
      (m < e.mbar → m * (e.up (e.f ((h - 1) * m)) - e.vp m) = e.β * θ')} := by
  ext h
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hE, hb, hle, hsl⟩ := ce_iff.1 hs 0
    have hx : (s 0).2.2 = ((s 0).2.1 - 1) * (s 0).1 := by unfold Budget at hb; linarith
    refine ⟨hE.2.1, (s 0).1, e.theta (s 1), hE.1, ⟨_, ce_shift hs 1, rfl⟩, ?_, ?_⟩
    · have := hle; unfold Economy.lhs at this; rwa [hx] at this
    · intro hm; have := hsl hm; unfold Economy.lhs at this; rwa [hx] at this
  · rintro ⟨hh, m, θ', hm, ⟨s', hs', rfl⟩, hle, hsl⟩
    set a : ℝ × ℝ × ℝ := (m, h, (h - 1) * m) with ha
    have hb : Budget a := by simp only [Budget, ha]; ring
    have hX : a.2.2 ∈ e.XSet := set_25_2_X e hlo hhi hm hh hb
    have hF : e.Feas a (e.theta (s' 0)) := ⟨⟨hm, hh, hX⟩, hb, hle, hsl⟩
    exact ⟨ccons a s', ce_cons hF hs', rfl⟩

end LS.CredibleGovernmentII
