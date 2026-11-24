/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationSolutions.SecondOrder
import HMPerturbationTools.Canonical

/-!
# Second order: the coefficients of the perturbation parameter

HM, §3.3.3, (3.46)–(3.53), pp. 135–138. The shock `ε` takes the value `e k` with probability
`p k`, with `E ε = 0` and `E εεᵀ = I` (`HM.PerturbationTools.IsCanonShock`); `η = Ωε`; expectations
are the finite sums `∑ₖ pₖ (·)`.

* The trace step on p. 138: `E[ηᵀMη] = tr(MΩΩᵀ)` (`so_trace_expect`), from `E ηηᵀ = ΩΩᵀ`
  (`so_cov`), and `E[(Nη)ᵀG(Nη)] = tr(NᵀGNΩΩᵀ)` (`so_quad_expect`).
* (3.52): the block-trace operator `trm` (`trm`) and its expectation form
  `E[(ηᵀX₁η, …, ηᵀX_mη)] = trm(XΩΩᵀ)` (`trm_expect`); `E M₁₁ = trm((I ⊗ ΩΩᵀ)h^y_zz)`
  (`eq_3_51_expect`).
* (3.48)–(3.51): `f_σ = NΩε` with `N` (`soN`, `eq_3_48`) and
  `f_σσ = (h^x_σσ, 0, M, 0, 0, h^y_σσ)` (`soFss`).
* (3.53): from the expectation of (3.46),
  `−trm((I ⊗ Nᵀ)g_ssNΩΩᵀ) − g_y'trm((I ⊗ ΩΩᵀ)h^y_zz)`
  `= (g_y + g_y')h^y_σσ + (g_x' + g_y'h^y_x)h^x_σσ` (`eq_3_53`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

/-- **HM, (3.52)**, p. 138 (Gomme and Klein 2011): the block-trace operator: for `X` made of `m`
square blocks `X₁, …, X_m` stacked vertically, `trm X = (tr X₁, …, tr X_m)`. -/
def trm {m n : Type*} [Fintype n] (A : Matrix (m × n) n ℝ) : m → ℝ :=
  fun i => ∑ j, A (i, j) j

/-- HM, p. 94: `E[(Ωε)ₐ(Ωε)_b] = (ΩΩᵀ)ₐ_b` for a shock with `E εεᵀ = I`. -/
theorem so_cov {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e)
    (Om : Matrix (Fin nz) (Fin nz) ℝ) (a b : Fin nz) :
    ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) = (Om * Omᵀ) a b := by
  have h1 : ∀ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) =
      ∑ s, ∑ r, Om a s * Om b r * (p k * (e k s * e k r)) := fun k => by
    rw [canon_prod2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  calc ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)
      = ∑ k, ∑ s, ∑ r, Om a s * Om b r * (p k * (e k s * e k r)) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ s, ∑ r, Om a s * Om b r * ∑ k, p k * (e k s * e k r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ s, Om a s * Om b s := by
        simp_rw [hε.cov_id]
        simp [mul_ite]
    _ = (Om * Omᵀ) a b := by simp [mul_apply]

/-- **HM, p. 138**: `E[ηᵀMη] = tr(MΩΩᵀ)` for `η = Ωε`, `E εεᵀ = I`. -/
theorem so_trace_expect {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om M : Matrix (Fin nz) (Fin nz) ℝ) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k))) = (M * (Om * Omᵀ)).trace := by
  have h0 : ∀ (q : ℝ) (v : Fin nz → ℝ), q * (v ⬝ᵥ (M *ᵥ v)) =
      ∑ a, ∑ b, M a b * (q * (v a * v b)) := fun q v => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∀ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k))) =
      ∑ a, ∑ b, M a b * (p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)) := fun k => h0 _ _
  have hsym : ∀ a b, (Om * Omᵀ) a b = (Om * Omᵀ) b a := fun a b => by
    simp only [mul_apply, transpose_apply, mul_comm]
  calc ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k)))
      = ∑ k, ∑ a, ∑ b, M a b * (p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ a, ∑ b, M a b * ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, M a b * (Om * Omᵀ) b a := by simp_rw [so_cov hε Om, hsym]
    _ = (M * (Om * Omᵀ)).trace := by simp only [Matrix.trace, Matrix.diag, mul_apply]

/-- **HM, p. 138**: `E[(NΩε)ᵀG(NΩε)] = tr(NᵀGNΩΩᵀ)`. -/
theorem so_quad_expect {nz K : ℕ} {S : Type*} [Fintype S] {p : Fin K → ℝ}
    {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (N : Matrix S (Fin nz) ℝ) (G : Matrix S S ℝ) :
    ∑ k, p k * ((N *ᵥ (Om *ᵥ e k)) ⬝ᵥ (G *ᵥ (N *ᵥ (Om *ᵥ e k)))) =
      (Nᵀ * G * N * (Om * Omᵀ)).trace := by
  rw [← so_trace_expect hε Om (Nᵀ * G * N)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (Om *ᵥ e k) Nᵀ, vecMul_transpose]

/-- **HM, (3.52)**, p. 138: `E[(ηᵀX₁η, …, ηᵀX_mη)] = trm(XΩΩᵀ)` for `η = Ωε`. -/
theorem trm_expect {nz K : ℕ} {m : Type*} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (X : Matrix (m × Fin nz) (Fin nz) ℝ) (i : m) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => X (i, a) b) *ᵥ (Om *ᵥ e k))) =
      trm (X * (Om * Omᵀ)) i :=
  so_trace_expect hε Om _

/-- HM, p. 138: `trm((I ⊗ A)H) = trm(HA)`: the blocks `AHᵢ` and `HᵢA` have equal traces. -/
theorem trm_kron_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix n n ℝ)
    (H : Matrix (m × n) n ℝ) : trm (((1 : Matrix m m ℝ) ⊗ₖ A) * H) = trm (H * A) := by
  funext i
  have hent : ∀ j b, (((1 : Matrix m m ℝ) ⊗ₖ A) * H) (i, j) b = ∑ c, A j c * H (i, c) b := by
    intro j b
    simp [mul_apply, Fintype.sum_prod_type, one_apply]
  simp only [trm, hent, mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    mul_comm (A j c) (H (i, c) j)

/-- **HM, (3.51)**, p. 138: `E M₁₁ = (tr(h^{y₁}_zzΩΩᵀ), …) = trm((I ⊗ ΩΩᵀ)h^y_zz)`, where
`M₁₁ = (ηᵀh^{yᵢ}_zzη)ᵢ`. -/
theorem eq_3_51_expect {nz K : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] {p : Fin K → ℝ}
    {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (Hzz : Matrix (Y × Fin nz) (Fin nz) ℝ) (i : Y) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (i, a) b) *ᵥ (Om *ᵥ e k))) =
      trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) i := by
  rw [trm_kron_comm, trm_expect hε]

/-- **HM, (3.48)**, p. 136: `f_σ = NΩε_{t+1}` with `N = [0; I; h^y_z; 0; 0; 0]` (rows
`x', z', y', x, z, y`). -/
def soN {X Y : Type*} {nz : ℕ} (hyz : Matrix Y (Fin nz) ℝ) :
    Matrix (soState X (Fin nz) Y) (Fin nz) ℝ :=
  fromRows (fromRows 0 (fromRows 1 hyz)) (fromRows 0 (fromRows 0 0))

/-- **HM, (3.47)–(3.48)**, p. 136: with `h^x_σ = 0`, `h^y_σ = 0` ((2.32a)), the vector
`f_σ = (h^x_σ, η, h^y_xh^x_σ + h^y_zη + h^y_σ, 0, 0, h^y_σ)` of (3.47) is `Nη`, `η = Ωε_{t+1}`. -/
theorem eq_3_48 {X Y : Type*} [Fintype X] {nz : ℕ} (hyx : Matrix Y X ℝ)
    (hyz : Matrix Y (Fin nz) ℝ) {hxs : X → ℝ} {hys : Y → ℝ} (hxs0 : hxs = 0) (hys0 : hys = 0)
    (η : Fin nz → ℝ) :
    (Sum.elim (Sum.elim hxs (Sum.elim η (hyx *ᵥ hxs + hyz *ᵥ η + hys)))
      (Sum.elim 0 (Sum.elim 0 hys)) : soState X (Fin nz) Y → ℝ) = soN hyz *ᵥ η := by
  subst hxs0 hys0
  simp only [soN, fromRows_mulVec, zero_mulVec, one_mulVec, mulVec_zero, zero_add, add_zero]

/-- **HM, (3.49)**, p. 136: `f_σσ = (h^x_σσ, 0, M, 0, 0, h^y_σσ)`. -/
def soFss {X Y : Type*} {nz : ℕ} (hxss : X → ℝ) (Mv hyss : Y → ℝ) :
    soState X (Fin nz) Y → ℝ :=
  Sum.elim (Sum.elim hxss (Sum.elim 0 Mv)) (Sum.elim 0 (Sum.elim 0 hyss))

/-- The block `i` of `(I ⊗ Nᵀ)GN` is `NᵀGᵢN`. -/
theorem so_block_IAH {S E Z : Type*} [Fintype S] [Fintype E] [DecidableEq E]
    (N : Matrix S Z ℝ) (G : Matrix (E × S) S ℝ) (i : E) :
    (Matrix.of fun a b => (((1 : Matrix E E ℝ) ⊗ₖ Nᵀ) * G * N) (i, a) b) =
      Nᵀ * (Matrix.of fun r1 r2 => G (i, r1) r2) * N := by
  ext a b
  rw [of_apply, cr_entry_IAH]
  simp only [mul_apply, transpose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring

/-- HM, p. 137: `g_sf_σσ = g_x'h^x_σσ + g_y'M + g_yh^y_σσ` (the other blocks of `f_σσ` are zero). -/
theorem so_gs_fss {X Y E : Type*} [Fintype X] [Fintype Y] {nz : ℕ}
    (gs : Matrix E (soState X (Fin nz) Y) ℝ) (hxss : X → ℝ) (Mv hyss : Y → ℝ) :
    gs *ᵥ soFss hxss Mv hyss =
      gs.submatrix id (fun j => Sum.inl (Sum.inl j)) *ᵥ hxss +
        gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ Mv +
        gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) *ᵥ hyss := by
  funext i
  simp only [mulVec, dotProduct, soFss, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.add_apply,
    submatrix_apply, id]

/-- **HM, (3.46)–(3.53)**, pp. 135–138: if the expectation of the second `σ`-derivative (3.46)
vanishes for each equation `i`,
`E[(f_σ)ᵀgⁱ_ssf_σ + (g_sf_σσ)ᵢ] = 0` with `f_σ = NΩε` (3.48) and
`f_σσ = (h^x_σσ, 0, M₁₁ + h^y_σσ + h^y_xh^x_σσ, 0, 0, h^y_σσ)` (3.49)–(3.51), then
`−trm((I ⊗ Nᵀ)g_ssNΩΩᵀ) − g_y'trm((I ⊗ ΩΩᵀ)h^y_zz)`
`= (g_y + g_y')h^y_σσ + (g_x' + g_y'h^y_x)h^x_σσ`. -/
theorem eq_3_53 {X Y E : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype E]
    [DecidableEq E] {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (gs : Matrix E (soState X (Fin nz) Y) ℝ)
    (gss : Matrix (E × soState X (Fin nz) Y) (soState X (Fin nz) Y) ℝ)
    (hyz : Matrix Y (Fin nz) ℝ) (hyx : Matrix Y X ℝ) (Hzz : Matrix (Y × Fin nz) (Fin nz) ℝ)
    (hxss : X → ℝ) (hyss : Y → ℝ)
    (h346 : ∀ i, ∑ k, p k *
      ((soN hyz *ᵥ (Om *ᵥ e k)) ⬝ᵥ
          ((Matrix.of fun a b => gss (i, a) b) *ᵥ (soN hyz *ᵥ (Om *ᵥ e k))) +
        (gs *ᵥ soFss hxss
          ((fun j => (Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k))) + hyss +
            hyx *ᵥ hxss) hyss) i) = 0) :
    -trm (((1 : Matrix E E ℝ) ⊗ₖ (soN (X := X) hyz)ᵀ) * gss * soN hyz * (Om * Omᵀ)) -
        gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ
          trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) =
      (gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) +
          gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j)))) *ᵥ hyss +
        (gs.submatrix id (fun j => Sum.inl (Sum.inl j)) +
          gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) * hyx) *ᵥ hxss := by
  funext i
  have h := h346 i
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [so_quad_expect hε Om, ← so_block_IAH] at h
  have hq : ∀ Xm : Matrix (E × Fin nz) (Fin nz) ℝ,
      ((Matrix.of fun a b => Xm (i, a) b) * (Om * Omᵀ)).trace = trm (Xm * (Om * Omᵀ)) i :=
    fun Xm => rfl
  rw [hq] at h
  have hM := eq_3_51_expect hε Om Hzz
  have hlin : ∑ k, p k * (gs *ᵥ soFss hxss
      ((fun j => (Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k))) + hyss +
        hyx *ᵥ hxss) hyss) i =
      (gs.submatrix id (fun j => Sum.inl (Sum.inl j)) *ᵥ hxss) i +
        (gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ
          (trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) + hyss + hyx *ᵥ hxss)) i +
        (gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) *ᵥ hyss) i := by
    simp_rw [so_gs_fss, mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hε.sum_one, one_mul]
    have hrow : ∀ v : Y → ℝ, (gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ v) i =
        ∑ j, gs (i) (Sum.inl (Sum.inr (Sum.inr j))) * v j := fun v => rfl
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hkey : ∑ j, ∑ k, p k * (gs i (Sum.inl (Sum.inr (Sum.inr j))) *
        ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k)))) =
        ∑ j, gs i (Sum.inl (Sum.inr (Sum.inr j))) *
          trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) j :=
      Finset.sum_congr rfl fun j _ => by
        rw [← hM j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [hkey]
  rw [hlin] at h
  simp only [Pi.add_apply, mulVec_add] at h
  simp only [Pi.sub_apply, Pi.neg_apply, add_mulVec, Pi.add_apply, ← mulVec_mulVec]
  linarith

end HM.PerturbationSolutions
