module

public import LiebMasterReductionLean.ScalarStep

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Direct (A : Matrix I I ℂ) (B : Matrix J J ℂ) := Matrix.fromBlocks A 0 0 B

open scoped MatrixOrder in
theorem direct_psd {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Direct A B).PosSemidef := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hu : (Direct X Y)ᴴ = Direct Xᴴ Yᴴ := by
    ext i j
    cases i <;> cases j <;> simp [Direct]
  have h := posSemidef_conjTranspose_mul_self (Direct X Y)
  rw [hu] at h
  simpa [Direct, Matrix.fromBlocks_multiply, Matrix.star_eq_conjTranspose] using h

theorem cut_sum {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hA : A.PosSemidef) :
    (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent ≤
      A.permanent := by
  have he : (Sum.elim Sum.inl Sum.inr : I ⊕ J → I ⊕ J) = id := by
    funext z
    cases z <;> rfl
  have h := cut hA Sum.inl Sum.inr
  rwa [he, mixed_eq, mixed_eq, mixed_eq, submatrix_id_id] at h

omit [DecidableEq I] [DecidableEq J] in
theorem direct_cross_zero (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (z : Set I × Set J) (hz : z ≠ (∅,∅)) :
    crossVector (Direct A B) Sum.inl Sum.inr z = 0 := by
  unfold crossVector minorValue
  by_cases he : z.1 = ∅
  · have hn : z.2 ≠ ∅ := fun h => hz (Prod.ext he h)
    apply mixed_zero
    have : IsEmpty z.1 := Set.isEmpty_coe_sort.mpr he
    rw [Fintype.card_eq_zero (α := z.1)]
    exact fun h => hn (Set.isEmpty_coe_sort.mp (Fintype.card_eq_zero_iff.mp h.symm))
  · obtain ⟨i,hi⟩ := Set.ne_empty_iff_nonempty.mp he
    rw [mixed_sum]
    exact Finset.sum_eq_zero fun g _ => Finset.prod_eq_zero (Finset.mem_univ (⟨i,hi⟩ : z.1)) rfl

theorem direct_permanent {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Direct A B).permanent = A.permanent * B.permanent := by
  let C := Direct A B
  have hc := direct_psd hA hB
  have hm := exchange_psd hc Sum.inl Sum.inr
  have he := exchange_identity hc.isHermitian Sum.inl Sum.inr
  have hid : (Sum.elim Sum.inl Sum.inr : I ⊕ J → I ⊕ J) = id := by
    funext z
    cases z <;> rfl
  have hz : Function.update (crossVector C Sum.inl Sum.inr) (∅,∅) 0 = 0 := by
    funext z
    by_cases h : z = (∅,∅)
    · subst z
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne h]
      exact direct_cross_zero A B z h
  rw [hid, mixed_eq, submatrix_id_id, peel_axis hm.isHermitian _ _ (no_exchange_off hc _ _), hz] at he
  simp only [crossVector, exchangeKernel, of_apply, Set.compl_empty, minor_univ, minor_empty,
    mixed_eq, star_one, mul_one, one_mul, star_zero, zero_dotProduct, add_zero] at he
  exact he

omit [DecidableEq I] [DecidableEq J] in
theorem term_sum (A : Matrix (I ⊕ J) (I ⊕ J) ℂ) (g : Perm I) (h : Perm J) :
    term A (Equiv.sumCongr g h) = term (A.submatrix Sum.inl Sum.inl) g *
      term (A.submatrix Sum.inr Sum.inr) h :=
  Fintype.prod_sum_type _

end Lieb
