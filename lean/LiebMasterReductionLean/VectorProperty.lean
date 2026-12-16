module

public import LiebMasterReductionLean.MinimalOrbit
public import LiebMasterReductionLean.SolvableLiebCore

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {H : Subgroup (Perm I)} {L : Subgroup (Perm J)}

theorem property_permanent (A : Matrix I I ℂ) : LiebSolvable.permanent A = A.permanent := by
  rw [perm_rows]
  unfold LiebSolvable.permanent
  congr 1
  ext
  simp

theorem vectorAt_iff_gram (H : Subgroup (Perm I)) (A : Matrix I I ℂ) :
    VectorAt H A ↔
    (LiebSolvable.permanent A • (1 : Matrix H H ℂ) -
      LiebSolvable.orbitGram H A).PosSemidef := by
  unfold VectorAt Positive
  have he : LiebSolvable.permanent A = A.permanent := (property_permanent _)
  rw [he]
  apply iff_of_eq
  apply congrArg Matrix.PosSemidef
  ext g k : 1
  change ((if k*g⁻¹ = 1 then A.permanent else 0) - term A (k*g⁻¹).val) =
    A.permanent * (1 : Matrix H H ℂ) g k - ∏ r, A (g.val r) (k.val r)
  simp only [translate_term,mul_inv_eq_one,Matrix.one_apply]
  by_cases h : g = k
  · simp [h]
  simp [h,Ne.symm h]

theorem vector_of_property (e : I ≃ J) (he : ∀ g : H, e.permCongr g.val ∈ L)
    (hl : LiebSolvable.HasPropertyP L) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    VectorAt H A := by
  let f (g : H) : L := ⟨_,he g⟩
  have hi : Function.Injective f := fun g k h => Subtype.ext
    (e.permCongr.injective (congrArg Subtype.val h))
  have hh := (hl _ (hp.submatrix e.symm)).submatrix f
  rw [show LiebSolvable.permanent (A.submatrix e.symm e.symm) =
      A.permanent from (property_permanent _).trans (perm_reindex A e.symm)] at hh
  apply (vectorAt_iff_gram H A).mpr
  rw [show LiebSolvable.permanent A = A.permanent from (property_permanent _)]
  convert hh using 1
  ext g k : 1
  change A.permanent * (1 : Matrix H H ℂ) g k - (∏ r, A (g.val r) (k.val r)) =
    A.permanent * (1 : Matrix L L ℂ) (f g) (f k) -
      ∏ r, A (e.symm ((f g).val r)) (e.symm ((f k).val r))
  simp only [Matrix.one_apply,hi.eq_iff]
  congr 1
  exact (show (∏ r, A (g.val r) (k.val r)) =
    ∏ r, A (e.symm ((f g).val (e r))) (e.symm ((f k).val (e r))) by simp [f]).trans
    (e.prod_comp (fun r => A (e.symm ((f g).val r)) (e.symm ((f k).val r))))

end Lieb.Reduction
