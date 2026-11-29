/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Lotteries

/-!
# Lotteries for firms: the aggregate production function and capacity utilisation

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.6, pp. 1230-1234.

Firms (measure `Z < 1`) produce `g(n)` if they employ `n ≥ 1` (29.6.1), with `g(0) = 0`,
`g(1) = γ`, `g′ > 0` strictly decreasing. The stand-in household with wage `w` and profits `Π`
solves `max_{ψ ∈ [0,1]} u(wψ + Π) − ψA` (`lotH`).

* `lot_F_concave`: the aggregate production function (29.6.2) is concave on `[0, ∞)` (the
  book's "convex" means the aggregate technology is a convex set).
* `lot_F_max`: with `k ≤ min{N, Z}` active firms sharing `N` equally (each at least one worker)
  output is `kg(N/k) ≤ F(N)`, with equality at `k = min{N, Z}`: "the maximum number of firms is
  operating".
* (29.6.3): `N = 0` is not an equilibrium (`lot_reject_N0`), `N = 1` is not (`lot_reject_N1`),
  and an interior equilibrium `N ∈ (0, 1)` exists (`lot_interior_eq`, the book only rejects the
  corners); with `A = 0` the household works with probability one (`lot_A0_full`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set

/-- The stand-in household's objective with wage `w`, profits `Π` and disutility `A` (LS,
p. 1233): `H(ψ) = u(wψ + Π) − ψA`. -/
def lotH (u : ℝ → ℝ) (w P A ψ : ℝ) : ℝ := u (w * ψ + P) - ψ * A

/-- The supergradient inequality for the household objective. -/
theorem lot_H_supergrad {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {w P A ψ ψ₀ : ℝ} (hx : 0 ≤ w * ψ + P)
    (hx₀ : 0 ≤ w * ψ₀ + P) :
    lotH u w P A ψ ≤ lotH u w P A ψ₀ + (w * du (w * ψ₀ + P) - A) * (ψ - ψ₀) := by
  have := lot_supergrad_le hu hdu hx hx₀
  simp only [lotH]
  nlinarith

/-- The strict supergradient inequality for the household objective (`w ≠ 0`, `ψ ≠ ψ₀`). -/
theorem lot_H_supergrad_lt {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) {w P A ψ ψ₀ : ℝ} (hw : w ≠ 0) (hne : ψ ≠ ψ₀)
    (hx : 0 ≤ w * ψ + P) (hx₀ : 0 ≤ w * ψ₀ + P) :
    lotH u w P A ψ < lotH u w P A ψ₀ + (w * du (w * ψ₀ + P) - A) * (ψ - ψ₀) := by
  have := lot_supergrad hu hdu hx hx₀ (fun h ↦ hne (mul_left_cancel₀ hw (by linarith)))
  simp only [lotH]
  nlinarith

/-- `g(x)/x` is nonincreasing on `(0, ∞)` (concavity and `g(0) = 0`). -/
theorem lot_g_ratio {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) (hg0 : g 0 = 0) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    g x / x ≤ g y / y := by
  have hx : 0 < x := hy.trans_le hyx
  have hc := lot_g_concave hg hdg
  have := hc.2 (mem_Ici.2 hx.le) (mem_Ici.2 (le_refl (0 : ℝ))) (div_nonneg hy.le hx.le)
    (by rw [sub_nonneg, div_le_one hx]; exact hyx : 0 ≤ 1 - y / x) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hg0] at this
  rw [div_mul_cancel₀ _ hx.ne'] at this
  rw [div_le_div_iff₀ hx hy]
  have h2 := mul_le_mul_of_nonneg_left this hx.le
  have e : x * (y / x * g x) = g x * y := by field_simp
  linarith

/-- LS, p. 1232 (with the correction that (29.6.2) is concave, i.e. the aggregate technology is
convex): `F` is concave on `[0, ∞)`. -/
theorem lot_F_concave {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z) :
    ConcaveOn ℝ (Ici 0) (lotF Z γ g) := by
  have hc := lot_g_concave hg hdg
  have h1 : ConcaveOn ℝ (Ici 0) (fun N : ℝ ↦ N * γ) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Ici 0) (fun N : ℝ ↦ Z * g (N / Z)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have := hc.2 (mem_Ici.2 (div_nonneg (mem_Ici.1 hx) hZ.le))
      (mem_Ici.2 (div_nonneg (mem_Ici.1 hy) hZ.le)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (a * x + b * y) / Z = a * (x / Z) + b * (y / Z) := by field_simp
    rw [e]
    nlinarith
  refine (h1.inf h2).congr fun N hN ↦ ?_
  rw [lot_F_eq_min hg hdg hg0 hg1 hZ (mem_Ici.1 hN)]
  rfl

/-- LS, p. 1231: with `k ∈ (0, min{N, Z}]` active firms each employing `N/k ≥ 1`, output
`kg(N/k)` is at most `F(N)`, and `k = min{N, Z}` attains `F(N)`. -/
theorem lot_F_max {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) {γ Z N k : ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = γ) (hZ : 0 < Z)
    (hk : 0 < k) (hkN : k ≤ N) (hkZ : k ≤ Z) :
    k * g (N / k) ≤ lotF Z γ g N ∧ min N Z * g (N / min N Z) = lotF Z γ g N := by
  have hN : 0 < N := hk.trans_le hkN
  have hm : 0 < min N Z := lt_min hN hZ
  have heq : min N Z * g (N / min N Z) = lotF Z γ g N := by
    simp only [lotF]
    split_ifs with h
    · rw [min_eq_left h.le, div_self hN.ne', hg1]
    · rw [min_eq_right (not_lt.1 h)]
  refine ⟨?_, heq⟩
  rw [← heq]
  have hle : N / min N Z ≤ N / k := div_le_div_of_nonneg_left hN.le hk (le_min hkN hkZ)
  have hr := lot_g_ratio hg hdg hg0 (div_pos hN hm) hle
  rw [div_le_div_iff₀ (div_pos hN hk) (div_pos hN hm)] at hr
  have e1 : k * g (N / k) * (N / min N Z) = g (N / k) * (N / min N Z) * k := by ring
  have hk' : k * g (N / k) = g (N / k) * (N / min N Z) * k / (N / min N Z) := by
    field_simp
  rw [hk']
  rw [div_le_iff₀ (div_pos hN hm)]
  have : g (N / k) * (N / min N Z) * k = g (N / k) * (N / min N Z) / (N / k) * N := by
    field_simp
  rw [this]
  have h3 : g (N / k) * (N / min N Z) / (N / k) ≤ g (N / min N Z) := by
    rw [div_le_iff₀ (div_pos hN hk)]; linarith
  have h4 : min N Z * g (N / min N Z) * (N / min N Z) = g (N / min N Z) * N := by
    field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 hN.le

/-- LS, p. 1232: by the first inequality of (29.6.3), `A/u′(0) < γ`, `N = 0` is not an
equilibrium: with `N < Z` the wage is `γ` and profits are zero, and some `ψ ∈ (0, 1]` gives the
household strictly more than `ψ = 0`. -/
theorem lot_reject_N0 {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    {γ A : ℝ} (hγ : 0 < γ) (h3 : A / du 0 < γ) :
    ∃ ψ, 0 < ψ ∧ ψ ≤ 1 ∧ lotH u γ 0 A 0 < lotH u γ 0 A ψ := by
  have h0 := hpos 0 le_rfl
  rw [div_lt_iff₀ h0] at h3
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (du 0 - A / γ)
    (by have : A / γ < du 0 := by rw [div_lt_iff₀ hγ]; linarith
        linarith)
  set ψ := min 1 (δ / (2 * γ)) with hψ
  have hψ0 : 0 < ψ := lt_min one_pos (by positivity)
  have hψ1 : ψ ≤ 1 := min_le_left _ _
  have hγψ : γ * ψ < δ := by
    have : ψ ≤ δ / (2 * γ) := min_le_right _ _
    have : γ * ψ ≤ γ * (δ / (2 * γ)) := mul_le_mul_of_nonneg_left this hγ.le
    have e : γ * (δ / (2 * γ)) = δ / 2 := by field_simp
    linarith
  have hd : A < γ * du (γ * ψ + 0) := by
    have := hball (x := γ * ψ + 0) (by
      rw [Real.dist_eq, sub_zero, add_zero, abs_of_pos (by positivity)]; exact hγψ)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    have : A / γ < du (γ * ψ + 0) := by linarith
    rwa [div_lt_iff₀ hγ, mul_comm] at this
  refine ⟨ψ, hψ0, hψ1, ?_⟩
  have := lot_H_supergrad_lt hu hdu (A := A) hγ.ne' hψ0.ne (by norm_num)
    (by positivity : 0 ≤ γ * ψ + 0)
  nlinarith

/-- LS, pp. 1232-1233: by the second inequality of (29.6.3), `g′(1/Z) < A/u′(Zg(1/Z))`, `N = 1`
is not an equilibrium: at full employment consumption is `c = Zg(1/Z)`, the wage `w = g′(1/Z)`
and profits `c − w`, and some `ψ < 1` gives the household strictly more than `ψ = 1`. -/
theorem lot_reject_N1 {u du g dg : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hcont : Continuous du) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAntiOn dg (Ici 0)) (hdgpos : ∀ x, 0 ≤ x → 0 < dg x) (hg0 : g 0 = 0)
    {Z A : ℝ} (hZ : 0 < Z) (h3 : dg (1 / Z) < A / du (Z * g (1 / Z)))
    (hdupos : 0 < du (Z * g (1 / Z))) :
    ∃ ψ, 0 ≤ ψ ∧ ψ < 1 ∧ lotH u (dg (1 / Z)) (Z * g (1 / Z) - dg (1 / Z)) A 1 <
      lotH u (dg (1 / Z)) (Z * g (1 / Z) - dg (1 / Z)) A ψ := by
  set w := dg (1 / Z)
  set c := Z * g (1 / Z)
  have hw : 0 < w := hdgpos _ (by positivity)
  have hc : 0 < c := by
    have := lot_strictMono hg hdg hdgpos le_rfl (by positivity : (0 : ℝ) < 1 / Z)
    rw [hg0] at this; positivity
  rw [lt_div_iff₀ hdupos] at h3
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (A / w - du c)
    (by have : du c < A / w := by rw [lt_div_iff₀ hw]; linarith
        linarith)
  set ε := min (1 / 2) (min (δ / (2 * w)) (c / w)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : w * ε < δ := by
    have : ε ≤ δ / (2 * w) := (min_le_right _ _).trans (min_le_left _ _)
    have : w * ε ≤ w * (δ / (2 * w)) := mul_le_mul_of_nonneg_left this hw.le
    have e : w * (δ / (2 * w)) = δ / 2 := by field_simp
    linarith
  have hεc : w * ε ≤ c := by
    have : ε ≤ c / w := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left this hw.le
    rwa [mul_div_cancel₀ _ hw.ne'] at this
  set ψ := 1 - ε
  have harg : w * ψ + (c - w) = c - w * ε := by simp only [ψ]; ring
  have hd : w * du (w * ψ + (c - w)) < A := by
    have := hball (x := w * ψ + (c - w)) (by
      rw [harg, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      exact hεδ)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    have : du (w * ψ + (c - w)) < A / w := by linarith
    rwa [lt_div_iff₀ hw, mul_comm] at this
  refine ⟨ψ, by simp only [ψ]; linarith, by simp only [ψ]; linarith, ?_⟩
  have := lot_H_supergrad_lt hu hdu (A := A) hw.ne' (show (1 : ℝ) ≠ ψ by simp only [ψ]; linarith)
    (by linarith : 0 ≤ w * 1 + (c - w)) (by rw [harg]; linarith)
  have hψ : 1 - ψ = ε := by simp only [ψ]; ring
  nlinarith

/-- LS, p. 1233: when `A = 0` the household "inelastically supplies one unit of labor": with a
positive wage and nonnegative profits, `ψ = 1` is strictly better than every `ψ ∈ [0, 1)`. -/
theorem lot_A0_full {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) {w P ψ : ℝ} (hw : 0 < w)
    (hP : 0 ≤ P) (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 1) : lotH u w P 0 ψ < lotH u w P 0 1 := by
  simp only [lotH, mul_zero, sub_zero, mul_one]
  exact lot_strictMono hu hdu hpos (by positivity) (by nlinarith)

/-- A competitive wage at aggregate employment `N` (LS, pp. 1231-1233): `γ` if `N < Z`,
`g′(N/Z)` if `N > Z`, anything in `[g′(1), γ]` at the kink `N = Z`. -/
def LotWage (Z γ : ℝ) (dg : ℝ → ℝ) (N w : ℝ) : Prop :=
  (N < Z ∧ w = γ) ∨ (N = Z ∧ dg 1 ≤ w ∧ w ≤ γ) ∨ (Z < N ∧ w = dg (N / Z))

/-- LS, p. 1232: restrictions (29.6.3) "guarantee an interior solution": there are `N ∈ (0, 1)`
and a competitive wage `w` at `N` such that the household, receiving profits `F(N) − wN`,
chooses `ψ = N`. -/
theorem lot_interior_eq {u du g dg : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : StrictAntiOn du (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 < du x) (hcont : Continuous du)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : StrictAntiOn dg (Ici 0))
    (hdgpos : ∀ x, 0 ≤ x → 0 < dg x) (hdgc : Continuous dg) {γ Z A : ℝ} (hg0 : g 0 = 0)
    (hg1 : g 1 = γ) (hZ0 : 0 < Z) (hZ1 : Z < 1) (h3a : A / du 0 < γ)
    (h3b : dg (1 / Z) < A / du (Z * g (1 / Z))) :
    ∃ N w, 0 < N ∧ N < 1 ∧ LotWage Z γ dg N w ∧
      ∀ ψ, 0 ≤ ψ → ψ ≤ 1 →
        lotH u w (lotF Z γ g N - w * N) A ψ ≤ lotH u w (lotF Z γ g N - w * N) A N := by
  have hγ : 0 < γ := by
    have := lot_strictMono hg hdg hdgpos le_rfl zero_lt_one; rw [hg0, hg1] at this; exact this
  have hdg1 := lot_g_slope hg hdg hg0 hg1
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  -- optimality from the first-order condition `w u′(F(N)) = A`
  have hopt : ∀ N w, 0 ≤ w → 0 ≤ lotF Z γ g N - w * N → 0 ≤ N →
      w * du (lotF Z γ g N) = A → ∀ ψ, 0 ≤ ψ → ψ ≤ 1 →
        lotH u w (lotF Z γ g N - w * N) A ψ ≤ lotH u w (lotF Z γ g N - w * N) A N := by
    intro N w hw hP hN hfoc ψ hψ0 _
    have := lot_H_supergrad (A := A) hu hdu (w := w) (P := lotF Z γ g N - w * N) (ψ := ψ)
      (ψ₀ := N) (by nlinarith) (by nlinarith)
    have e : w * N + (lotF Z γ g N - w * N) = lotF Z γ g N := by ring
    rw [e, hfoc, sub_self, zero_mul, add_zero] at this
    exact this
  have hFZ : lotF Z γ g Z = Z * γ := by
    simp only [lotF, lt_irrefl, ↓reduceIte, div_self hZ0.ne', hg1]
  rcases le_or_gt (γ * du (γ * Z)) A with hA | hA
  · -- case (a): an `N ∈ (0, Z]` with `γu′(γN) = A`
    have h0 := hpos 0 le_rfl
    rw [div_lt_iff₀ h0] at h3a
    set k : ℝ → ℝ := fun N ↦ γ * du (γ * N) with hk
    have hkc : ContinuousOn k (Icc 0 Z) :=
      (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).continuousOn
    obtain ⟨N, hNI, hNk⟩ := intermediate_value_Icc' hZ0.le hkc
      (show A ∈ Icc (k Z) (k 0) from ⟨hA, by simp only [hk, mul_zero]; linarith⟩)
    have hN0 : 0 < N := by
      rcases eq_or_lt_of_le hNI.1 with h | h
      · rw [← h] at hNk; simp only [hk, mul_zero] at hNk; linarith
      · exact h
    have hfoc : γ * du (γ * N) = A := hNk
    rcases eq_or_lt_of_le hNI.2 with h | h
    · refine ⟨N, γ, hN0, h ▸ hZ1, Or.inr (Or.inl ⟨h, hdg1.le, le_rfl⟩), ?_⟩
      rw [h] at hfoc ⊢
      exact hopt Z γ hγ.le (by rw [hFZ, mul_comm]; simp) hZ0.le
        (by rw [hFZ, mul_comm Z]; exact hfoc)
    · have hF : lotF Z γ g N = N * γ := by simp only [lotF, h, ↓reduceIte]
      refine ⟨N, γ, hN0, h.trans hZ1, Or.inl ⟨h, rfl⟩, ?_⟩
      refine hopt N γ hγ.le (by rw [hF]; simp [mul_comm]) hN0.le
        (by rw [hF, mul_comm N]; exact hfoc)
  · rcases le_or_gt (dg 1 * du (Z * γ)) A with hB | hB
    · -- case (b): the kink `N = Z`
      have hd := hpos (Z * γ) (by positivity)
      refine ⟨Z, A / du (Z * γ), hZ0, hZ1, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_⟩
      · rw [le_div_iff₀ hd]; exact hB
      · rw [div_le_iff₀ hd, mul_comm Z]; linarith
      · have hApos : 0 < A := lt_of_lt_of_le (mul_pos (hdgpos 1 zero_le_one) hd) hB
        refine hopt Z _ (div_nonneg hApos.le hd.le) ?_ hZ0.le ?_
        · rw [hFZ]
          have : A / du (Z * γ) ≤ γ := by rw [div_le_iff₀ hd, mul_comm Z]; linarith
          nlinarith
        · rw [hFZ, div_mul_cancel₀ _ hd.ne']
    · -- case (c): an `N ∈ (Z, 1)` with `g′(N/Z)u′(Zg(N/Z)) = A`
      set m : ℝ → ℝ := fun N ↦ dg (N / Z) * du (Z * g (N / Z)) with hm
      have hmc : ContinuousOn m (Icc Z 1) :=
        ((hdgc.comp (continuous_id.div_const Z)).mul
          (hcont.comp (continuous_const.mul (hgc.comp (continuous_id.div_const Z))))).continuousOn
      have hdu1 := hpos (Z * g (1 / Z)) (by
        have := lot_strictMono hg hdg hdgpos le_rfl (by positivity : (0 : ℝ) < 1 / Z)
        rw [hg0] at this; positivity)
      rw [lt_div_iff₀ hdu1] at h3b
      obtain ⟨N, hNI, hNm⟩ := intermediate_value_Icc' hZ1.le hmc
        (show A ∈ Icc (m 1) (m Z) from ⟨by simp only [hm, one_div] at h3b ⊢; linarith,
          by simp only [hm, div_self hZ0.ne', hg1]; linarith⟩)
      have hNZ : Z < N := by
        rcases eq_or_lt_of_le hNI.1 with h | h
        · rw [← h] at hNm; simp only [hm, div_self hZ0.ne', hg1] at hNm; linarith
        · exact h
      have hN1 : N < 1 := by
        rcases eq_or_lt_of_le hNI.2 with h | h
        · rw [h] at hNm; simp only [hm, one_div] at hNm h3b; linarith
        · exact h
      have hF : lotF Z γ g N = Z * g (N / Z) := by simp only [lotF, not_lt.2 hNZ.le, ↓reduceIte]
      have hx : 0 ≤ N / Z := div_nonneg (hZ0.trans hNZ).le hZ0.le
      refine ⟨N, dg (N / Z), hZ0.trans hNZ, hN1, Or.inr (Or.inr ⟨hNZ, rfl⟩), ?_⟩
      refine hopt N _ (hdgpos _ hx).le ?_ (hZ0.trans hNZ).le (by rw [hF]; exact hNm)
      -- profits are nonnegative: `g(x) ≥ xg′(x)`
      rw [hF]
      have := lot_supergrad_le hg hdg (le_refl (0 : ℝ)) hx
      rw [hg0] at this
      have e : dg (N / Z) * N = Z * (dg (N / Z) * (N / Z)) := by field_simp
      rw [e]
      nlinarith

end LS.SearchMatchingLotteries
