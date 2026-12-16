module

public import LiebMasterReductionLean.ResolventParts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Resolvent
open Real Set Filter MeasureTheory Topology
variable {x y t : ℝ}
def logdensity (x t : ℝ) := log (1+x*t) * exp (-t)

theorem log_bound (hx : 0 < x) (ht : 0 < t) :
    0 ≤ logdensity x t ∧ logdensity x t ≤ x * (t * exp (-t)) := by
  unfold logdensity
  rw [← mul_assoc]
  exact ⟨mul_nonneg (log_nonneg (by nlinarith)) (exp_pos _).le,
    mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+x*t)]) (exp_pos _).le⟩

theorem log_int (hx : 0 < x) : IntegrableOn (logdensity x) (Ioi 0) := by
  refine ((Tilt.weighted_exp (le_refl 0)).1.const_mul x).mono' ?_ ?_
  · exact (show ContinuousOn (logdensity x) (Ioi 0) by
      unfold logdensity
      fun_prop (disch := intro t ht; have : 0 < t := ht; positivity)).aestronglyMeasurable
        measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (log_bound hx ht).1]
  exact (log_bound hx ht).2

theorem log_lim (hx : 0 < x) : Tendsto (logdensity x) atTop (𝓝 0) := by
  have h := Tilt.weighted_exp_limit.const_mul x
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (log_bound hx ht).1
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (log_bound hx ht).2

theorem log_deriv (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (logdensity x) (x * (exp (-t)/(1+x*t)) - logdensity x t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.const_mul x).const_add 1).log (by dsimp; positivity)).mul h.neg.exp) using 1
  · rfl
  simp only [Pi.neg_apply,logdensity]
  ring

theorem C_def (hx : 0 < x) : (∫ t in Ioi 0, logdensity x t) = C x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := logdensity x)
    (f' := fun t => x * (exp (-t)/(1+x*t)) - logdensity x t)
    (fun _ ht => log_deriv hx ht)
    (((I_int hx).const_mul _).sub (log_int hx))
    (log_lim hx)
  rw [integral_sub ((I_int hx).const_mul _) (log_int hx),integral_const_mul, ← I_def,
    show logdensity x 0 = 0 by simp [logdensity],sub_zero,sub_eq_zero] at h
  exact h.symm

theorem C_nn (hx : 0 < x) : 0 ≤ C x := mul_nonneg hx.le (I_range hx).1

theorem decreasing (hx : 0 < x) (h : x ≤ y) : I y ≤ I x := by
  rw [I_def,I_def]
  refine integral_mono_ae (I_int (hx.trans_le h)) (I_int hx) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right h hp.le) _)

end Resolvent
end Lieb
