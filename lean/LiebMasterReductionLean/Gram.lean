module

public import LiebMasterReductionLean.Characters
public import LiebMasterReductionLean.Wreath

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J K : Type}

theorem ones_psd (J : Type) : (Matrix.of fun _ _ : J => (1 : ℂ)).PosSemidef := by
  have he : (Matrix.of fun _ _ : J => (1 : ℂ)) =
      vecMulVec (star (fun _ => (1 : ℂ))) (fun _ => 1) := by
    ext i j
    simp [vecMulVec]
  rw [he]
  exact posSemidef_vecMulVec_star_self _

/-- Products of Gram entries are positive kernels by successive Schur products. -/
theorem product_psd {A : Matrix K K ℂ} (hA : A.PosSemidef) (f : J → I → K)
    (s : Finset I) :
    (Matrix.of fun i j => ∏ r ∈ s, A (f i r) (f j r)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using ones_psd J
  | @insert r s hr ih =>
    simp_rw [Finset.prod_insert hr]
    exact (hA.submatrix (fun i => f i r)).hadamard ih

/-- Compression to vectors constant on the second coordinate. -/
theorem sum_fibres_psd [Fintype J] [Fintype I] {M : Matrix (J × I) (J × I) ℂ}
    (hM : M.PosSemidef) :
    (Matrix.of fun i j => ∑ g, ∑ h, M (i,g) (j,h)).PosSemidef := by
  let C : Matrix (J × I) J ℂ := Matrix.of fun p i => if p.1 = i then 1 else 0
  have he : (Matrix.of fun i j => ∑ g, ∑ h, M (i,g) (j,h)) = Cᴴ * (M * C) := by
    have aux (f : J → I → ℂ) (i : J) :
        (∑ x, ∑ y, if x = i then f x y else (0 : ℂ)) = ∑ y, f i y := by
      rw [Finset.sum_comm]
      simp
    ext i j
    simp [Matrix.mul_apply, C, Fintype.sum_prod_type, aux]
  rw [he, ← Matrix.mul_assoc]
  exact hM.conjTranspose_mul_mul_same _

variable [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

omit [DecidableEq I] in
theorem translate_term (C : Matrix I I ℂ) (g h : H) :
    term C (h * g⁻¹).val = ∏ r, C (g.val r) (h.val r) := by
  unfold term
  rw [← Equiv.prod_comp g.val (fun r => C r ((h * g⁻¹).val r))]
  simp

/-- Gram matrices of weighted packet sums, simultaneously for any finite
family of lists in a common positive semidefinite kernel. -/
theorem packet_kernel_psd [Fintype J] {A : Matrix K K ℂ} (hA : A.PosSemidef)
    (f : J → I → K) (w : H → ℂ)
    (hw : (Matrix.of fun g h : H => w (h * g⁻¹)).PosSemidef) :
    (Matrix.of fun i j => ∑ h : H, w h * term (A.submatrix (f i) (f j)) h.val).PosSemidef := by
  let T : Matrix J J ℂ :=
    Matrix.of fun i j => ∑ h : H, w h * term (A.submatrix (f i) (f j)) h.val
  let M : Matrix (J × H) (J × H) ℂ := Matrix.of fun p q =>
    w (q.2 * p.2⁻¹) * term (A.submatrix (f p.1) (f q.1)) (q.2 * p.2⁻¹).val
  have hm : M.PosSemidef := by
    dsimp only [M]
    simp_rw [translate_term]
    exact (hw.submatrix Prod.snd).hadamard
      (product_psd hA (fun (p : J × H) r => f p.1 (p.2.val r)) Finset.univ)
  have hs : (Matrix.of fun i j => ∑ g, ∑ h, M (i,g) (j,h)) = (Fintype.card H : ℂ) • T := by
    ext i j
    have he (g : H) : ∑ h, M (i,g) (j,h) = T i j :=
      Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun h : H =>
        w h * term (A.submatrix (f i) (f j)) h.val)
    simp only [Matrix.of_apply, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Matrix.smul_apply, smul_eq_mul]
  have h := sum_fibres_psd hm
  rw [hs] at h
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh := h.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℂ) (Fintype.card H)))
  rw [inv_smul_smul₀ hc] at hh
  exact hh

theorem immanant_nonneg {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    0 ≤ immanant ρ.character A := by
  apply mul_nonneg
  · rw [Representation.char_one]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact (packet_kernel_psd hA (fun _ : Unit => id) ρ.character
      (character_facts ρ).1).diag_nonneg (i := ())

theorem permanent_kernel_psd [Fintype J] {A : Matrix K K ℂ} (hA : A.PosSemidef)
    (f : J → I → K) :
    (Matrix.of fun i j => (A.submatrix (f i) (f j)).permanent).PosSemidef := by
  have h := packet_kernel_psd (H := ⊤) hA f (fun _ => 1) (ones_psd _)
  have he (C : Matrix I I ℂ) :
      ∑ g : (⊤ : Subgroup (Perm I)), (1 : ℂ) * term C g.val = C.permanent := by
    rw [perm_rows]
    simp only [one_mul]
    exact Equiv.sum_comp Subgroup.topEquiv.toEquiv (term C)
  simp_rw [he] at h
  exact h

theorem permanent_nonneg {A : Matrix I I ℂ} (hA : A.PosSemidef) : 0 ≤ A.permanent :=
  (permanent_kernel_psd hA (fun _ : Unit => id)).diag_nonneg (i := ())

theorem signed_kernel_psd {a b : ℕ} {A : Pack a b} (hA : A.PosSemidef) :
    (prices A permanent).PosSemidef := permanent_kernel_psd hA Prod.mk

end Lieb
