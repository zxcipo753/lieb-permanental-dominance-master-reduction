module

public import LiebMasterReductionLean.LaplacePair

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Resolvent
variable {A F t : ℝ}

def joint (A F t : ℝ) := exp (-t)/((1+A*t)*(1+F*t))

def K (A F : ℝ) := ∫ t in Ioi 0, joint A F t

theorem joint_int (ha : 0 ≤ A) (hf : 0 ≤ F) : IntegrableOn (joint A F) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
  · refine (show ContinuousOn (joint A F) (Ioi 0) from ?_).aestronglyMeasurable measurableSet_Ioi
    unfold joint
    fun_prop (disch := intro t ht; have : 0 < t := ht; positivity)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have h : 0 < t := ht
  rw [joint,Real.norm_of_nonneg (by positivity)]
  exact div_le_self (exp_pos _).le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem K_nn (ha : 0 ≤ A) (hf : 0 ≤ F) : 0 ≤ K A F := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have : 0 < t := ht
  unfold joint
  positivity

theorem K_symm (A F : ℝ) : K A F = K F A := by
  unfold K joint
  simp_rw [mul_comm (1+A*_ : ℝ) (1+F*_)]

theorem K_anti {B : ℝ} (ha : 0 ≤ A) (hf : 0 ≤ F) (he : A ≤ B) : K B F ≤ K A F := by
  refine integral_mono_ae (joint_int (ha.trans he) hf) (joint_int ha hf) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have : 0 < t := ht
  unfold joint
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by gcongr)

theorem K_diff (ha : 0 < A) (hf : 0 < F) :
    (A-F) * K A F = C A - C F := by
  rw [K,C,C,I_def,I_def,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((I_int ha).const_mul _) ((I_int hf).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : 0 < t := ht
  unfold joint
  field_simp
  ring

theorem K_equal (ha : 0 < A) : A * K A A = 1 - I A := by
  have he : K A A = V A 0 - A * V A 1 := by
    rw [K,V,V,← integral_const_mul,← integral_sub (v_int 0 ha) ((v_int 1 ha).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have : 0 < t := ht
    simp only [joint,v,m,pow_zero,one_mul,pow_one,z]
    field_simp
    ring
  have h := split 0 ha
  rw [initial,recurrence 0 ha] at h
  norm_num at h
  rw [he,I]
  linarith

end Laplace
end Lieb
