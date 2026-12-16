module

public import LiebMasterReductionLean.TraceInduction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Type} [Group H] [Fintype H]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {J K : Type} [Fintype J] {N : Subgroup (Perm I)} {A : Matrix K K ℂ}

def cosetEntry (ρ : Representation ℂ H V) (f : N →* H) (u v : H) (C : Matrix I I ℂ) :=
  (ρ.character 1)⁻¹ * ∑ g : N, ρ.character (v * f g * u⁻¹) * term C g.val

theorem coset_psd (ρ : Representation ℂ H V) (f : N →* H) (hp : A.PosSemidef)
    (x : J → I → K) (u : J → H) :
    (Matrix.of fun i j => cosetEntry ρ f (u i) (u j) (A.submatrix (x i) (x j))).PosSemidef := by
  let w (i j : J) (g : N) := ρ.character (u j * f g * (u i)⁻¹)
  let T : Matrix J J ℂ :=
    Matrix.of fun i j => ∑ h : N, w i j h * term (A.submatrix (x i) (x j)) h.val
  let M : Matrix (J × N) (J × N) ℂ := Matrix.of fun p q =>
    w p.1 q.1 (q.2 * p.2⁻¹) * term (A.submatrix (x p.1) (x q.1)) (q.2 * p.2⁻¹).val
  have hm : M.PosSemidef := by
    have hh := ((character_facts ρ).1.submatrix
      (fun p : J × N => u p.1 * f p.2)).hadamard
      (product_psd hp (fun (p : J × N) r => x p.1 (p.2.val r)) Finset.univ)
    dsimp only [M,w]
    simp_rw [translate_term,map_mul,map_inv,mul_assoc]
    simpa only [hadamard,of_apply,submatrix_apply,_root_.mul_inv_rev,mul_assoc] using hh
  have hs : (Matrix.of fun i j => ∑ g, ∑ h, M (i,g) (j,h)) = (Fintype.card N : ℂ) • T := by
    ext i j
    have he (g : N) : ∑ h, M (i,g) (j,h) = T i j :=
      Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun h : N =>
        w i j h * term (A.submatrix (x i) (x j)) h.val)
    simp only [Matrix.of_apply, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Matrix.smul_apply, smul_eq_mul]
  have h := sum_fibres_psd hm
  rw [hs] at h
  have hc : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh := h.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℂ) (Fintype.card N)))
  rw [inv_smul_smul₀ hc] at hh
  exact hh.smul (inv_nonneg.mpr (show 0 ≤ ρ.character 1 by
    rw [Representation.char_one]; exact Nat.cast_nonneg _))

omit [Fintype H] in
theorem coset_self (ρ : Representation ℂ H V) (f : N →* H)
    (u : H) (C : Matrix I I ℂ) :
    cosetEntry ρ f u u C = immanant (Representation.character (ρ.comp f)) C := by
  have he (g : N) : ρ.character (u * f g * u⁻¹) = (Representation.character (ρ.comp f)) g := by
    rw [Representation.char_mul_comm,inv_mul_cancel_left]
    rfl
  rw [cosetEntry,immanant,Representation.char_one,Representation.char_one]
  simp_rw [he]


theorem coset_squared (ρ : Representation ℂ H V) (f : N →* H) (hh : Upper N)
    (hp : A.PosSemidef) (x y : I → K) (u v : H) :
    ‖cosetEntry ρ f u v (A.submatrix x y)‖ ^ 2 ≤
      (A.submatrix x x).permanent.re * (A.submatrix y y).permanent.re := by
  have he := psd_edge (coset_psd ρ f hp (fun i : Bool => if i then y else x)
    (fun i : Bool => if i then v else u)) false true
  simp only [of_apply,Bool.false_eq_true,ite_false,ite_true,coset_self] at he
  let σ : Representation ℂ N V := ρ.comp f
  exact he.trans (mul_le_mul (Complex.re_le_re (upper_all hh (hp.submatrix x) σ))
    (Complex.re_le_re (upper_all hh (hp.submatrix y) σ))
    (Complex.nonneg_iff.mp (immanant_nonneg σ (hp.submatrix y))).1
    (Complex.nonneg_iff.mp (permanent_nonneg (hp.submatrix x))).1)

end Reduction
end Lieb
