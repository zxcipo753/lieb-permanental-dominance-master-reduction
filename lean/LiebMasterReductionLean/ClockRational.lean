module

public import LiebMasterReductionLean.ClockScale

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
open Panels

def corNum (z : ℤ) := 15*unit^2*z^3 + 5*unit^3*z^2 - 3*unit^5
def drNum (z : ℤ) := 2*unit^2*z^3 + unit^3*z^2 - unit^5
def slopeNum (z l : ℤ) := z*l-(z-unit)*unit

theorem val_four (x : ℤ) : val (4*x) = 4*val x := by rw [val,val,Int.cast_mul];push_cast;ring
theorem val_four' (x : ℤ) : val (x*4) = val x*4 := by rw [mul_comm,val_four,mul_comm]

variable {z l : ℤ}

theorem cor_eq (hz : 0 < z) : val (corNum z)/val (30*z^5) = correction (1/val z) := by
  have hh : (0:ℝ) < z := by exact_mod_cast hz
  have hp := unit_pos
  rw [val_ratio,correction,val,corNum]
  push_cast
  field_simp
  ring

theorem dr_eq (hz : 0 < z) : val (drNum z)/val (2*z^5) = drift (1/val z) := by
  have hh : (0:ℝ) < z := by exact_mod_cast hz
  have hp := unit_pos
  rw [val_ratio,drift,dSlope,val,drNum]
  push_cast
  field_simp

theorem J_up (hz : unit < z) (hl : val l ≤ log (val z)) :
    J (val z-1) ≤ val (quotUp (z-unit-l) (z-unit)) := by
  refine le_trans ?_ (le_quotUp _ (sub_pos.mpr hz))
  have ht : 1 < val z := val_unit ▸ val_lt.mpr hz
  rw [J,add_sub_cancel,val_sub,val_sub,val_unit]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl hl) (sub_nonneg.mpr ht.le)

theorem js_eq (hz : unit < z) (l : ℤ) :
    val (slopeNum z l) / val ((z-unit)^2) =
    (val z * val l - (val z-1)) / (val z-1)^2 := by
  rw [val_ratio,slopeNum]
  have hp := unit_pos
  have ht : (unit:ℝ) < z := by exact_mod_cast hz
  have hh := sub_pos.mpr ht
  unfold val
  push_cast
  rw [show (z:ℝ)/unit - 1 = (z-unit)/unit by field_simp]
  field_simp

theorem js_down (hz : unit < z) (hl : val l ≤ log (val z)) :
    val (quot (slopeNum z l) ((z-unit)^2)) ≤ jSlope (val z-1) := by
  have hh := sub_pos.mpr hz
  have hp := val_pos.mpr (unit_z.trans hz)
  refine (quot_le _ (by positivity : 0 < (z-unit)^2)).trans ?_
  rw [js_eq hz,jSlope,add_sub_cancel]
  gcongr

theorem js_up (hz : unit < z) (hl : log (val z) ≤ val l) :
    jSlope (val z-1) ≤ val (quotUp (slopeNum z l) ((z-unit)^2)) := by
  have hh := sub_pos.mpr hz
  have hp := val_pos.mpr (unit_z.trans hz)
  refine le_trans ?_ (le_quotUp _ (by positivity : 0 < (z-unit)^2))
  rw [js_eq hz,jSlope,add_sub_cancel]
  gcongr

end Clock
end Lieb
