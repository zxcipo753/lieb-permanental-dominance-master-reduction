module

public import LiebMasterReductionLean.AffineShortfall

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

namespace Mean
variable [DecidableEq I]

theorem wick_mean {K : Type} [Fintype K] [DecidableEq K] (Y : Matrix I K ℂ) :
    Mean (fun z => ∏ i, ‖proj (fun k => Y k i) z‖^2) (Yᴴ * Y).permanent.re := by
  refine ⟨?_,congrArg Complex.re (wick Y)⟩
  have hi (x y : K → I) := (paired_integrable x y).const_mul (coeff Y x * star (coeff Y y))
  have h : Integrable (fun z => (↑((∏ i, ‖proj (fun k => Y k i) z‖^2) * gaussian z) : ℂ)) := by
    simp_rw [expand_integrand]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y
  exact h.re

omit [DecidableEq I] in
theorem diag {K : Type} (Y : Matrix I K ℂ) (i : K) :
    (Yᴴ * Y) i i = (square (fun k => Y k i) : ℂ) := (square_cast _).symm

theorem one_proj (v : I → ℂ) : Mean (fun z => ‖proj v z‖^2) (square v) := by
  let Y := Matrix.of (fun i (_ : Fin 1) => v i)
  refine (wick_mean Y).change (fun z => by simp [Y]) ?_
  rw [permanent_eq_elem_of_subsingleton _ 0,diag,Complex.ofReal_re]
  rfl

theorem two_proj (u v : I → ℂ) :
    Mean (fun z => ‖proj u z‖^2 * ‖proj v z‖^2) (square u * square v + ‖proj u v‖^2) := by
  let Y := Matrix.of (fun i (j : Fin 2) => ![u i,v i] j)
  refine (wick_mean Y).change (fun z => by rw [Fin.prod_univ_two]; rfl) ?_
  have hp := posSemidef_conjTranspose_mul_self Y
  rw [perm_two,← hp.isHermitian.apply 1 0,diag,diag,
    ← norm_sq_complex,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
  rfl

theorem coord_proj (u : I → ℂ) (i : I) :
    Mean (fun z => ‖proj u z‖^2 * ‖z i‖^2) (square u + ‖u i‖^2) := by
  let v : I → ℂ := Pi.single i 1
  refine (two_proj u v).change ?_ ?_
  · intro z
    simp [proj,dotProduct,v,Pi.single_apply]
  simp [proj,dotProduct,v,Pi.single_apply,square,apply_ite norm,ite_pow]

end Mean
end Affine
end Lieb
