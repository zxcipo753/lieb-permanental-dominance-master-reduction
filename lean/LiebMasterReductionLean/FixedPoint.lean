module

public import LiebMasterReductionLean.ResolventFraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
/-- Units of one trillionth. Only the integer encodings are computed.
All numerical comparisons below are transferred to the reals. -/
def unit : ℤ := 1000000000000
def val (x : ℤ) : ℝ := x/(unit:ℝ)

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
theorem unit_z : (0:ℤ) < unit := by decide

@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_unit : val unit = 1 := div_self unit_pos.ne'
@[simp] theorem val_add (x y : ℤ) : val (x+y) = val x + val y := by simp [val,add_div]
@[simp] theorem val_neg (x : ℤ) : val (-x) = -val x := by simp [val,neg_div]
@[simp] theorem val_sub (x y : ℤ) : val (x-y) = val x - val y := by simp [val,sub_div]
@[simp] theorem val_abs (x : ℤ) : val |x| = |val x| := by
  rw [val,val,Int.cast_abs,abs_div,abs_of_pos unit_pos]
@[simp] theorem val_le {x y : ℤ} : val x ≤ val y ↔ x ≤ y := by
  rw [val,val,div_le_div_iff_of_pos_right unit_pos,Int.cast_le]
@[simp] theorem val_lt {x y : ℤ} : val x < val y ↔ x < y := by
  rw [val,val,div_lt_div_iff_of_pos_right unit_pos,Int.cast_lt]
@[simp] theorem val_nonneg {x : ℤ} : 0 ≤ val x ↔ 0 ≤ x := by
  rw [← val_zero,val_le]
@[simp] theorem val_pos {x : ℤ} : 0 < val x ↔ 0 < x := by
  rw [← val_zero,val_lt]

theorem val_ratio (x y : ℤ) : val x / val y = (x:ℝ) / y := by
  have := unit_pos
  unfold val
  rw [div_div_div_cancel_right₀ this.ne']

theorem div_bounds (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ((x/y:ℤ):ℝ) ≤ (x:ℝ)/y ∧ (x:ℝ)/y ≤ ((x/y:ℤ):ℝ)+1 := by
  have hp : (0:ℝ) < y := by exact_mod_cast hy
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Int.ediv_mul_le x hy.ne'
  · have h := Int.emod_lt_of_pos x hy
    have e := Int.emod_add_mul_ediv x y
    exact_mod_cast (show x ≤ (x/y+1)*y by linarith)

theorem rounded (x : ℤ) :
    |val (x/unit) - (x:ℝ)/(unit:ℝ)^2| ≤ val 1 := by
  have h := div_bounds x unit_z
  rw [val,val,pow_two,← div_div,← sub_div,abs_div,abs_of_pos unit_pos]
  exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩)
    unit_pos.le)

theorem rounded_mul (x y : ℤ) :
    |val (x*y/unit) - val x*val y| ≤ val 1 := by
  convert rounded (x*y) using 3
  simp only [val,Int.cast_mul]
  ring

theorem rounded_cross (x y z w : ℤ) :
    |val ((x*y+z*w)/unit) - (val x*val y+val z*val w)| ≤ val 1 := by
  convert rounded (x*y+z*w) using 3
  simp only [val,Int.cast_add,Int.cast_mul]
  ring

theorem upper_sum (x y z w u v : ℤ) :
    val x*val y+val z*val w+val u*val v ≤ val ((x*y+z*w+u*v)/unit)+val 1 := by
  have h := (abs_le.mp (rounded (x*y+z*w+u*v))).1
  simp only [Int.cast_add,Int.cast_mul] at h
  unfold val at *
  simp only [div_eq_mul_inv] at *
  ring_nf at h ⊢
  linarith only [h]

end Fixed
end Lieb
