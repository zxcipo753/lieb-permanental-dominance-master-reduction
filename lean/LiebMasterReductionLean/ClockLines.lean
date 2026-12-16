module

public import LiebMasterReductionLean.ClockIncrement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
structure Line where
  c : ℤ
  m : ℤ

namespace Line

def eval (l : Line) (q : ℝ) := val l.c + val l.m * q

def linked (l r : Line) := decide (60000000000 ≤ r.m) &&
  (decide (440000000000 ≤ r.m) ||
    (decide (r.m < l.m) && decide ((l.m-r.m)*1300000000000 ≤ (r.c-l.c)*r.m)))

def ready (l : Line) (y : ℝ) : Prop :=
  0.06 ≤ val l.m ∧ target (axis y) ≤ val l.m * axis y

variable {l r : Line} {y : ℝ}

theorem ready_first (h : 440000000000 ≤ l.m) (hy : 0 ≤ y) : l.ready y := by
  have hp : 0.44 ≤ val l.m := by
    rw [show (0.44:ℝ) = val 440000000000 by norm_num [val,unit]]
    exact val_le.mpr h
  exact ⟨by linarith,(min_le_left _ _).trans
    (mul_le_mul_of_nonneg_right hp (axis_nn hy))⟩

theorem ready_next (h : l.linked r = true) (hy : 0 ≤ y)
    (he : r.eval (axis y) ≤ l.eval (axis y)) : r.ready y := by
  simp only [linked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hl,hu|⟨hs,hc⟩⟩
  · exact ready_first hu hy
  have hp : 0.06 ≤ val r.m := by
    rw [show (0.06:ℝ) = val 60000000000 by norm_num [val,unit]]
    exact val_le.mpr hl
  have ht : 0 < val l.m - val r.m := sub_pos.mpr (val_lt.mpr hs)
  have hb : (val l.m-val r.m)*1.3 ≤ (val r.c-val l.c)*val r.m := by
    rw [← val_sub,← val_sub,show (1.3:ℝ) = val 1300000000000 by norm_num [val,unit]]
    simp only [val,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by have := unit_pos; positivity)
  refine ⟨hp,(min_le_right _ _).trans (le_of_mul_le_mul_left ?_ ht)⟩
  unfold eval at he
  linarith only [hb,mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ val r.m)]

theorem ready_axis (h : l.ready y) :
    target y ≤ (val l.m*rate y)*y := by
  rcases le_total y 28 with he|he
  · rw [rate,ite_eq_left he,mul_one]
    have hh := h.2
    rwa [axis_low he] at hh
  have hh : rate y*y = 28 := by
    rcases he.eq_or_lt with e|e
    · norm_num [← e,rate]
    rw [rate,ite_eq_right e.not_ge,div_mul_cancel₀ _ (by linarith)]
  rw [mul_assoc,hh]
  exact (min_le_right _ _).trans (by linarith only [h.1])

end Line

end Clock
end Lieb
