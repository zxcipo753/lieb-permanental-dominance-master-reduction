module

public import LiebMasterReductionLean.TwoResolvents

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Resolvent
variable {A F x t : ℝ}

def tangent (A x t : ℝ) := joint A x t/(1+x*t)
def slope (A x : ℝ) := ∫ t in Ioi 0, tangent A x t

theorem tangent_int (ha : 0 < A) (hx : 0 < x) : IntegrableOn (tangent A x) (Ioi 0) := by
  refine (joint_int ha.le hx.le).mono' ?_ ?_
  · refine (show ContinuousOn (tangent A x) (Ioi 0) from ?_).aestronglyMeasurable measurableSet_Ioi
    unfold tangent joint
    fun_prop (disch := intro t ht; have : 0 < t := ht; positivity)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have : 0 < t := ht
  have h : 0 ≤ joint A x t := by unfold joint; positivity
  rw [tangent,Real.norm_of_nonneg (by positivity)]
  exact div_le_self h (le_add_of_nonneg_right (by positivity))

theorem slope_value (ha : 0 < A) (hx : 0 < x) :
    (A-x)*slope A x = A*K A x - (1-I x) := by
  rw [← K_equal hx,slope,K,K,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((joint_int ha.le hx.le).const_mul _) ((joint_int hx.le hx.le).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : 0 < t := ht
  unfold tangent joint
  field_simp
  ring

theorem K_tangent (ha : 0 < A) (hf : 0 ≤ F) (hx : 0 < x) :
    F*K A F ≤ x*K A x+(F-x)*slope A x := by
  rw [K,K,slope,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((joint_int ha.le hx.le).const_mul _) ((tangent_int ha hx).const_mul _)]
  refine integral_mono_ae ((joint_int ha.le hf).const_mul _)
    (((joint_int ha.le hx.le).const_mul _).add ((tangent_int ha hx).const_mul _)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have : 0 < t := ht
  unfold tangent joint
  field_simp
  linarith only [mul_nonneg (sq_nonneg (F-x)) this.le]

end Laplace
end Lieb
