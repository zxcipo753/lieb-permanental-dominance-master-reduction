module

public import LiebMasterReductionLean.CoordinateMoments

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

def delta (a : I → ℝ) (z : I → ℂ) := ∑ i, a i * (‖z i‖^2 - 1)
def Q (a : I → ℝ) (z : I → ℂ) := 1 + delta a z
def energy (a : I → ℝ) := ∑ i, a i ^ 2

theorem Q_cont (a : I → ℝ) : Continuous (Q a) := by unfold Q delta; fun_prop

theorem Q_lower {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (z : I → ℂ) :
    1 - ∑ i, a i ≤ Q a z := by
  rw [Q,sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  linarith only [mul_nonneg (ha i) (sq_nonneg ‖z i‖)]

theorem delta_mean (a : I → ℝ) : Mean (delta a) 0 := by
  have h := Mean.sum (fun i => ((Mean.coord i).sub (Mean.const 1)).mul (a i))
  exact h.change (fun _ => rfl) (by simp)

theorem Q_mean (a : I → ℝ) : Mean (Q a) 1 :=
  ((Mean.const 1).add (delta_mean a)).change (fun _ => rfl) (by norm_num)

theorem Q_tilted {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Mean (fun z => Q a (dilate a z)) (1 + energy a) := by
  have h := Mean.sum (fun i => (((Mean.coord i).mul (1+a i)).sub (Mean.const 1)).mul (a i))
  refine ((Mean.const 1).add h).change ?_ ?_
  · intro z
    rw [Q,delta]
    refine congrArg (1+·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← scaled_norm (ha i)]
    rfl
  simp [energy,sq]

variable [DecidableEq I]

theorem variance (a : I → ℝ) : Mean (fun z => delta a z ^ 2) (energy a) := by
  have h := Mean.sum fun i => Mean.sum fun j => (Mean.centered i j).mul (a i * a j)
  refine h.change ?_ ?_
  · intro z
    rw [delta,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [energy,sq]

theorem Q_second (a : I → ℝ) : Mean (fun z => Q a z ^ 2) (1 + energy a) :=
  (((Mean.const 1).add ((delta_mean a).mul 2)).add (variance a)).change
    (fun _ => by unfold Q; ring) (by ring)

end Affine
end Lieb
