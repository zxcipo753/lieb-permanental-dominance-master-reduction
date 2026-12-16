module

public import LiebMasterReductionLean.SubpackInduction
public import LiebMasterReductionLean.FixedLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def axis (q : ℝ) := if q ≤ 28 then q else 28 + 28*log (q/28)
def rate (q : ℝ) := if q ≤ 28 then (1:ℝ) else 28/q

variable {x y : ℝ}

theorem rate_pos (x : ℝ) : 0 < rate x := by
  rw [rate]
  split
  · exact zero_lt_one
  exact div_pos (by norm_num) (by linarith)

theorem axis_low (hx : x ≤ 28) : axis x = x := ite_eq_left hx
theorem axis_high (hx : 28 ≤ x) : axis x = 28+28*log (x/28) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,axis_low le_rfl]; norm_num
  exact ite_eq_right h.not_ge

theorem axis_le (x : ℝ) : axis x ≤ x := by
  rcases le_total x 28 with h|h
  · exact (axis_low h).le
  rw [axis_high h]
  have hp : 0 < x := by linarith
  linarith only [Real.log_le_sub_one_of_pos (show 0 < x/28 by positivity)]

theorem axis_support (x y : ℝ) : axis x ≤ axis y + rate y*(x-y) := by
  rcases le_total y 28 with h|h
  · rw [axis_low h,rate,ite_eq_left h]
    linarith only [axis_le x]
  have hp : 0 < y := by linarith
  have hz : rate y = 28/y := by
    rcases h.eq_or_lt with e|e
    · norm_num [← e,rate]
    exact ite_eq_right e.not_ge
  rw [hz,axis_high h]
  rcases le_total x 28 with hx|hx
  · rw [axis_low hx]
    have ht := Real.log_le_sub_one_of_pos (show 0 < 28/y by positivity)
    rw [← inv_div,Real.log_inv,inv_div] at ht
    have he : 28/y*y = 28 := div_mul_cancel₀ _ hp.ne'
    linarith only [ht,he,mul_le_mul_of_nonneg_right ((div_le_one hp).mpr h) (sub_nonneg.mpr hx)]
  have hh : 0 < x := by linarith
  rw [axis_high hx,Real.log_div hh.ne' (by norm_num),Real.log_div hp.ne' (by norm_num)]
  have ht := Real.log_le_sub_one_of_pos (div_pos hh hp)
  rw [Real.log_div hh.ne' hp.ne'] at ht
  rw [show 28/y*(x-y) = 28*(x/y-1) by field_simp]
  linarith only [ht]

theorem axis_mono : Monotone axis := fun x y h => by
  linarith only [axis_support x y,mul_nonpos_of_nonneg_of_nonpos (rate_pos y).le (sub_nonpos.mpr h)]

theorem axis_nn (hx : 0 ≤ x) : 0 ≤ axis x := (axis_low (by norm_num : (0:ℝ) ≤ 28)).symm.le.trans
  (axis_mono hx)

end Clock
end Lieb
