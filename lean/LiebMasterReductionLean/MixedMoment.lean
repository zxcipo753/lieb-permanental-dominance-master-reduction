module

public import LiebMasterReductionLean.QuadraticSquare

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K] (v : K → I → ℂ)

variable [DecidableEq I] {a : I → ℝ}

theorem mixed (u : I → ℂ) (ha : ∀ i, 0 ≤ a i) :
    Mean (fun z => ‖proj u z‖^2 * Q a (dilate a z))
      (square u * (1+energy a) + ∑ i, a i * (1+a i) * ‖u i‖^2) := by
  have h := Mean.sum fun i =>
    (((Mean.coord_proj u i).mul (1+a i)).sub (Mean.one_proj u)).mul (a i)
  refine ((Mean.one_proj u).add h).change ?_ ?_
  · intro z
    rw [Q,delta,mul_add,mul_one,Finset.mul_sum]
    refine congrArg (_+·) (Finset.sum_congr rfl fun i _ => ?_)
    change _ = ‖proj u z‖^2 * (a i * (‖(↑(√(1+a i)):ℂ)*z i‖^2 - 1))
    rw [scaled_norm (ha i)]
    ring
  rw [energy,mul_add,mul_one,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg (_+·) (Finset.sum_congr rfl fun i _ => ?_)
  ring

theorem mixed_bound {s : ℝ} (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i) (he : energy a ≤ s^2) :
    ∃ m, Mean (fun z => Y v z * Q a (dilate a z)) m ∧ m ≤ size v * (1+2*s^2+s) := by
  have h := Mean.sum fun j => mixed (v j) ha
  refine ⟨_,h.change (fun z => (Finset.sum_mul _ _ _).symm) rfl,?_⟩
  rw [size,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hf : ∑ i, a i*(1+a i)*‖v j i‖^2 ≤ (s*(1+s))*square (v j) := by
    rw [square,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi : a i ≤ s := le_of_sq_le_sq ((Finset.single_le_sum
      (fun i _ => sq_nonneg (a i)) (Finset.mem_univ i)).trans he) hs
    exact mul_le_mul hi (by linarith) (by linarith [ha i]) hs
  have hn : 0 ≤ square (v j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hf,mul_le_mul_of_nonneg_left he hn]

end Affine
end Lieb
