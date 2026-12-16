module

public import LiebMasterReductionLean.GaussianMean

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

theorem raw {K : Type} [Fintype K] [DecidableEq K]
    (Y : Matrix I K ℂ) (hu : ∀ i, (Yᴴ * Y) i i = 1) :
    Mean (fun z => ∏ i, ‖proj (fun k => Y k i) z‖^2) (Yᴴ * Y).permanent.re := by
  constructor
  · have he := blend_integrable (fun i => gram_unit hu i) (fun _ => le_refl (0:ℝ)) ∅
    simpa [blend,factor] using he
  exact (congrArg Complex.re (wick Y))

theorem coord_prod (i j : I) :
    Mean (fun z => ‖z i‖^2 * ‖z j‖^2) (1+(if i = j then 1 else 0)) := by
  let x : Fin 2 → I := ![i,j]
  let Y := Matrix.of fun k r => if k = x r then (1:ℂ) else 0
  have hp (r s) : (Yᴴ * Y) r s = if x r = x s then (1:ℂ) else 0 := by
    simp [Y,Matrix.mul_apply,eq_comm (a:=x s) (b:=x r)]
  have he (r) (z : I → ℂ) : proj (fun k => Y k r) z = z (x r) := by
    simp [proj,dotProduct,Y]
  refine (raw Y (fun r => by simp [hp])).change ?_ ?_
  · intro z
    rw [Fin.prod_univ_two,he,he]
    rfl
  rw [perm_two,hp,hp,hp,hp]
  by_cases h : i = j <;> simp [x,h,Ne.symm]

theorem centered (i j : I) :
    Mean (fun z => (‖z i‖^2-1)*(‖z j‖^2-1)) (if i = j then 1 else 0) :=
  ((((coord_prod i j).sub (coord i)).sub (coord j)).add (const 1)).change
    (fun _ => by ring) (by ring)

end Mean
end Affine
end Lieb
