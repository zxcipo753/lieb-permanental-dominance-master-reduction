module

public import LiebMasterReductionLean.SmallDeterminant
public import LiebMasterReductionLean.LinkedSquares

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SquareTerms
variable {b : ℕ} {C : Square b}

def single (C : Square b) : Pack 1 b := C.submatrix Prod.fst Prod.fst

def links (C : Square b) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j => if i = j then 0 else ‖C i j‖^2

theorem single_perm (C : Square b) : (single C).permanent = C.permanent :=
  perm_reindex C (Equiv.prodUnique (Fin b) (Fin 1))

theorem single_pair (hp : C.PosSemidef) (hu : ∀ r, C r r = 1)
    {i j : Fin b} (h : i ≠ j) : packetValue (single C) {i,j} = 1+‖C i j‖^2 := by
  let f : Fin 2 → Fin b := ![i,j]
  have he : pairBlock (single C) i j = single (C.submatrix f f) := rfl
  rw [value_pair _ h,he,single_perm,perm_two]
  change (C i i*C j j + C i j*C j i).re = _
  rw [hu,hu,← hp.isHermitian.apply j i,← norm_sq_complex,one_mul,
    Complex.add_re,Complex.one_re,Complex.ofReal_re]

theorem budget (hp : C.PosSemidef) (hu : ∀ r, C r r = 1) :
    TwoEnds.Budget (single C) (links C) 2 := by
  refine ⟨hp.submatrix _,fun i => ?_,fun i j => ite_nonneg le_rfl (sq_nonneg _),
    fun _ => ite_eq_left rfl,?_⟩
  · rw [packetP,permanent_eq_elem_of_subsingleton _ 0]
    change 1 ≤ (C i i).re
    rw [hu,Complex.one_re]
  intro i j h
  rw [single_pair hp hu h,links,of_apply,ite_eq_right h]
  linarith only [sq_nonneg (‖C i j‖^2)]

theorem exact_price (hu : ∀ r, C r r = 1) :
    (1+links C).permanent = ∑ g : Perm (Fin b), ‖term C g‖^2 := by
  have he (i j : Fin b) : (1+links C) i j = ‖C i j‖^2 := by
    by_cases h : i = j
    · subst j; simp [links,hu]
    simp [links,h]
  rw [perm_rows]
  simp only [term,norm_prod,he,Finset.prod_pow]

theorem small (hp : C.PosSemidef) (hu : ∀ r, C r r = 1)
    (hr : ∀ i, Route.radius (links C) i ≤ 1/2) :
    (C ⊙ Cᵀ).permanent ≤ C.permanent^2 := by
  have hh := TwoEnds.small (budget hp hu) hr
  rw [single_perm,exact_price hu] at hh
  rw [← Reduction.squared_terms hp]
  exact (cast_mono hh).trans_eq (by rw [Complex.ofReal_pow,real_cast (permanent_nonneg hp)])

end SquareTerms
end Lieb
