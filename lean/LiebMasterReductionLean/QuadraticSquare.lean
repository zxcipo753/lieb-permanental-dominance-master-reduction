module

public import LiebMasterReductionLean.QuadraticMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K] (v : K → I → ℂ)

def Y (z : I → ℂ) := ∑ j, ‖proj (v j) z‖^2
def size := ∑ j, square (v j)

theorem Y_nn (z : I → ℂ) : 0 ≤ Y v z := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem Y_cont : Continuous (Y v) := by
  unfold Y
  exact continuous_finsetSum _ fun j _ => (proj_cont (v j)).norm.pow 2

theorem size_nn : 0 ≤ size v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem projection_bound (u w : I → ℂ) : ‖proj u w‖^2 ≤ square u * square w := by
  let P := Matrix.of fun i (j : Fin 2) => ![u i,w i] j
  have h := psd_edge (posSemidef_conjTranspose_mul_self P) 0 1
  rw [Mean.diag,Mean.diag,Complex.ofReal_re,Complex.ofReal_re] at h
  exact h

variable [DecidableEq I]

theorem Y_mean : Mean (Y v) (size v) :=
  Mean.sum (fun j => Mean.one_proj (v j))

theorem Y_second : ∃ u, Mean (fun z => Y v z ^ 2) u ∧ u ≤ 2 * size v ^ 2 := by
  have h := Mean.sum fun i => Mean.sum fun j => Mean.two_proj (v i) (v j)
  refine ⟨_,h.change ?_ rfl,?_⟩
  · intro z
    rw [Y,sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [size,sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by linarith only [projection_bound (v i) (v j)]

end Affine
end Lieb
