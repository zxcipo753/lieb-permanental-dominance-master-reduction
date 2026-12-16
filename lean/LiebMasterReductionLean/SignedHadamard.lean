module

public import LiebMasterReductionLean.SignedAll

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction

variable {I : Type} [Fintype I] [DecidableEq I]

def interlace (I : Type) : I × Fin 2 ≃ I ⊕ I where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem two_factors {b : ℕ} (A B : Square b) :
    prices ((Direct A B).submatrix (interlace _) (interlace _)) permanent = A ⊙ B := by
  ext i j
  rw [prices,of_apply,perm_two]
  change A i j * B i j + (0:ℂ)*0 = A i j * B i j
  ring

theorem hadamard_bound (hs : SignedBlocks) {A B : Matrix I I ℂ}
    (hp : A.PosSemidef) (hq : B.PosSemidef) :
    (A ⊙ B).permanent ≤ A.permanent * B.permanent := by
  let e := (Fintype.equivFin I).symm
  have hy := hp.submatrix e
  have hz := hq.submatrix e
  have he := signed_all hs (Or.inl (rfl : 2 = 2))
    ((direct_psd hy hz).submatrix (interlace _))
  rw [two_factors,perm_reindex,direct_permanent hy hz,perm_reindex,perm_reindex] at he
  rw [← perm_reindex (A ⊙ B) e]
  exact he

theorem squared_terms {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    ((↑(∑ g : Perm I, ‖term A g‖^2)) : ℂ) = (A ⊙ Aᵀ).permanent := by
  rw [perm_rows,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [norm_sq_complex,term,star_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrArg (A i (g i) * ·) (hp.isHermitian.apply (g i) i)

theorem square_bound (hs : SignedBlocks) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    ∑ g : Perm I, ‖term A g‖^2 ≤ A.permanent.re^2 := by
  have he := hadamard_bound hs hp hp.transpose
  rw [← squared_terms hp,permanent_transpose,← real_cast (permanent_nonneg hp),
    ← Complex.ofReal_mul] at he
  exact (Complex.re_le_re he).trans_eq (sq _).symm

end Reduction
end Lieb
