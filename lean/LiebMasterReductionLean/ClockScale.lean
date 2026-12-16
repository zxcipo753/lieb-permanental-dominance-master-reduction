module

public import LiebMasterReductionLean.ClockRay
public import LiebMasterReductionLean.FixedFraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def down (x y : ℤ) := x*y/unit
def up (x y : ℤ) := -down (-x) y
def quot (x y : ℤ) := x*unit/y
def quotUp (x y : ℤ) := -quot (-x) y

theorem down_le (x y : ℤ) : val (down x y) ≤ val x*val y := mul_val_le _ _
theorem le_up (x y : ℤ) : val x*val y ≤ val (up x y) := by
  have h := down_le (-x) y
  rw [val_neg,neg_mul] at h
  rw [up,val_neg]
  linarith

theorem quot_le (x : ℤ) {y : ℤ} (h : 0 < y) : val (quot x y) ≤ val x / val y := by
  refine (floor_div _ h).trans_eq ?_
  rw [val_ratio,Int.cast_mul]
  have hp := unit_pos
  have hh : (0:ℝ) < y := by exact_mod_cast h
  field_simp

theorem le_quotUp (x : ℤ) {y : ℤ} (h : 0 < y) : val x / val y ≤ val (quotUp x y) := by
  have ht := quot_le (-x) h
  rw [val_neg,neg_div] at ht
  rw [quotUp,val_neg]
  linarith

def chordCheck (a b r : ℤ) : Bool :=
  decide (0 < b) && decide (unit ≤ r) &&
    decide (r^32*b ≤ a*unit^32) && decide (a*unit^32 ≤ (r+1)^32*b)

theorem chord_correct {a b r : ℤ} (h : chordCheck a b r = true) :
    val (logLo r) ≤ log ((a:ℝ)/b) ∧ log ((a:ℝ)/b) ≤ val (logHi (r+1)) := by
  simp only [chordCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hr⟩,h₁⟩,h₂⟩ := h
  have hu := unit_pos
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h₃ : val r ^ 32 ≤ (a:ℝ)/b := by
    rw [val,div_pow,div_le_div_iff₀ (by positivity) hp]
    exact_mod_cast h₁
  have h₄ : (a:ℝ)/b ≤ val (r+1) ^ 32 := by
    rw [val,div_pow,div_le_div_iff₀ hp (by positivity)]
    exact_mod_cast h₂
  have hr' : unit ≤ r+1 := by omega
  have hs : 1 ≤ val r := val_unit ▸ val_le.mpr hr
  have ht : 1 ≤ val (r+1) := val_unit ▸ val_le.mpr hr'
  exact ⟨Radial.log_lo _ hs h₃ (logLo_bound hr),
    Radial.log_hi _ ht ((pow_pos (zero_lt_one.trans_le hs) 32).trans_le h₃)
      h₄ (logHi_bound hr')⟩

end Clock
end Lieb
