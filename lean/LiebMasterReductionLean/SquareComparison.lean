module

public import LiebMasterReductionLean.EdgeApplications

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SquareTerms
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

theorem transfer {w : I → ℝ} (he : Rescaling A B w)
    (hb : (B ⊙ Bᵀ).permanent ≤ B.permanent^2) :
    (A ⊙ Aᵀ).permanent ≤ A.permanent^2 := by
  have hh : Rescaling (A ⊙ Aᵀ) (B ⊙ Bᵀ) (fun i => w i ^ 2) := by
    intro i j
    simp only [hadamard_apply,transpose_apply,he i j,he j i,Complex.ofReal_pow]
    ring
  rw [normalized_permanent hh,normalized_permanent he,mul_pow,Finset.prod_pow,
    Complex.ofReal_pow _ 2]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (cast_mono (sq_nonneg _)) 2)

theorem of_entropy (hc : TwoEnds.EdgeEntropy) (hp : A.PosSemidef) :
    (A ⊙ Aᵀ).permanent ≤ A.permanent^2 := by
  obtain ⟨B,w,hb,hu,_,he⟩ := normalize_all hp
  apply transfer he
  let e := (Fintype.equivFin I).symm
  rw [← perm_reindex (B ⊙ Bᵀ) e,← perm_reindex B e]
  exact unit_of_entropy hc (hb.submatrix e) (fun _ => hu _)

end SquareTerms

theorem square_exterior (hc : TwoEnds.EdgeEntropy) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (C : Matrix I I ℂ),
      C.PosSemidef → (C ⊙ Cᵀ).permanent ≤ C.permanent^2) ∧
    (∀ a b : ℕ, 2 ≤ a → ∀ A : Pack a b, A.PosSemidef →
      ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent) := by
  refine ⟨fun _ _ _ _ => SquareTerms.of_entropy hc,?_⟩
  intro a b ha A hp
  rcases ha.eq_or_lt with h|h
  · subst a
    exact Binary.determinant_of_entropy hc hp
  exact determinant_packets h hp

end Lieb
