module

public import LiebMasterReductionLean.ClockAnchor

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def borderNum (x : ℤ) := min (2800*unit-1800*x) (1522*unit-380*x)
def raw (x k q : ℤ) := 1000*(x*unit+k*q)+k*borderNum x
def divisor (x : ℤ) := 1000*x*unit

theorem val_min (x y : ℤ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  rw [min_eq_right h,min_eq_right (val_le.mpr h)]

theorem borderNum_eq (x : ℤ) : val (borderNum x) / 1000 = threshold (val x) := by
  rw [borderNum,val_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000),threshold]
  congr 1 <;> simp only [val,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] <;>
    have := unit_pos <;> field_simp <;> ring

theorem raw_eq (x k q : ℤ) (hx : 0 < x) :
    (raw x k q : ℝ) / divisor x = height (val k) (val x) (val q) / val x := by
  rw [height,← borderNum_eq]
  simp only [raw,divisor,val,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  have := unit_pos
  field_simp
  ring

structure Angle where
  x : ℤ
  r : ℤ

namespace Angle

def check (a : Angle) :=
  decide (782500000000 ≤ a.x) && decide (a.x ≤ unit) && chordCheck unit a.x a.r

def price (a : Angle) := -logHi (a.r+1)
def Y (a : Angle) (k q : ℤ) := height (val k) (val a.x) (val q) / val a.x

variable {a : Angle} {k q r : ℤ}

theorem valid (ha : a.check = true) : validShape (val a.x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  rw [validShape,show (0.7825:ℝ) = val 782500000000 by norm_num [val,unit],val_le]
  exact ⟨ha.1.1,(val_le.mpr ha.1.2).trans_eq val_unit⟩

theorem log_price (ha : a.check = true) : val a.price ≤ log (val a.x) := by
  have hh := (chord_correct (Bool.and_eq_true_iff.mp ha).2).2
  rw [← inv_div,Real.log_inv,← val] at hh
  rw [price,val_neg]
  linarith only [hh]

theorem Y_log (ha : a.check = true) (hr : chordCheck (raw a.x k q) (divisor a.x) r = true) :
    val (logLo r) ≤ log (a.Y k q) ∧ log (a.Y k q) ≤ val (logHi (r+1)) := by
  have hh := chord_correct hr
  rw [raw_eq _ _ _ (val_pos.mp (valid ha).pos)] at hh
  exact hh
end Angle

end Clock
end Lieb
