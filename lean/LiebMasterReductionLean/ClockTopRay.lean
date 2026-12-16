module

public import LiebMasterReductionLean.ClockConstant

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
set_option maxHeartbeats 5000000 in
theorem at_four :
    costCheck 4000000000000 1092575679019 (fixedEntry 4000000000000).base = true ∧
    unit ≤ (fixedEntry 4000000000000).slope := by decide +kernel

theorem toll_scale {t : ℝ} (ht : 1 ≤ t) :
    Toll.A (4*t) ≤ Toll.A 4 + log t := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h : 1+(4*t)^2 ≤ (1+(4:ℝ)^2)*t^2 := by nlinarith only [ht]
  have h₁ := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_pow] at h₁
  rw [Toll.A,Toll.A,log_sqrt (by positivity),log_sqrt (by positivity)]
  push_cast at h₁
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine h₁.trans_eq ?_
  ring

theorem top_ray {x r : ℝ} (hx : validShape x) (hr : 4 ≤ r) :
    Toll.A r ≤ plan.J x 0 0 (max (√r) r) := by
  have ht : 1 ≤ r/4 := by linarith
  have he : 4*(r/4) = r := by ring
  have hv : val 4000000000000 = 4 := by norm_num [val,unit]
  have hp := ray_price hx (by norm_num : (0:ℝ) ≤ 4) hv.le ht
  have hc := cost_correct at_four.1 (by norm_num : (0:ℝ) ≤ 4) hv.ge
  have hl := toll_scale ht
  rw [he] at hl hp
  refine hl.trans ((add_le_add hc (le_mul_of_one_le_left (log_nonneg ht)
    (val_unit ▸ val_le.mpr at_four.2))).trans (hp.trans ?_))
  exact plan.J_mono hx _ _ (by linarith) (le_max_right _ _)

end Clock
end Lieb
