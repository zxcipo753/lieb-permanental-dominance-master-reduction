module

public import LiebMasterReductionLean.OrbitDeletion
public import LiebMasterReductionLean.UnsignedFour

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem vector_modulus (hp : A.PosSemidef) (T : Subgroup (Perm I))
    (hm : ((A.map (‖·‖)).permanent : ℂ) ≤ A.permanent) : VectorAt T A :=
  vector_of_absolute hp ((subgroup_abs_le T A).trans (Complex.re_le_re hm))

theorem vector_nonnegative (hp : A.PosSemidef) (T : Subgroup (Perm I))
    (ht : ∀ g, 0 ≤ term A g) : VectorAt T A := by
  apply vector_modulus hp T
  rw [perm_rows,perm_rows,Complex.ofReal_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun g _ => ?_
  change ((∏ i, ‖A i (g i)‖ : ℝ) : ℂ) = _
  rw [← norm_prod]
  exact norm_cast (ht g)

theorem vector_single [Subsingleton I] (hp : A.PosSemidef) (T : Subgroup (Perm I)) :
    VectorAt T A := by
  apply vector_nonnegative hp
  intro g
  exact Finset.prod_nonneg fun i _ => by rw [Subsingleton.elim (g i) i]; exact hp.diag_nonneg

theorem vector_two {B : Square 2} (hp : B.PosSemidef) (T : Subgroup (Perm (Fin 2))) :
    VectorAt T B :=
  vector_modulus hp T (two_modulus_diag hp).le

variable {b : ℕ} {C : Pack 4 b} {T : Subgroup (Perm (Fin b × Fin 4))}

theorem vector_dihedral (hp : C.PosSemidef)
    (hr : ∀ g : T, ∃ w : PairWords b, mapPairs w = g.val)
    (hu : ((prices C pairAbs).permanent : ℂ) ≤ C.permanent) : VectorAt T C :=
  vector_of_absolute hp ((record_pairs T hr C).trans (Complex.re_le_re hu))

theorem vector_dihedral_small (hl : 1 ≤ b) (hh : b ≤ 4) (hp : C.PosSemidef)
    (hr : ∀ g : T, ∃ w : PairWords b, mapPairs w = g.val) : VectorAt T C :=
  vector_dihedral hp hr (unsigned_through_four hl hh hp).2.2.2

theorem vector_dihedral_dense (hp : C.PosSemidef) (hu : ∀ r, C r r = 1)
    (hr : ∀ g : T, ∃ w : PairWords b, mapPairs w = g.val)
    (hd : ∀ i, 0.8 ≤ Route.signal (Route.edges (Discount.table C)) i) : VectorAt T C :=
  vector_dihedral hp hr (Discount.dihedral_dense hp hu hd).2.2.2

end Reduction
end Lieb
