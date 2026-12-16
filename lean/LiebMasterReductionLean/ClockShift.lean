module

public import LiebMasterReductionLean.ClockBoundary

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def ratio (a : ℤ) (k l : ℕ) :=
  quot (down a (table k).coeff) (table l).coeff

theorem ratio_le {a : ℤ} {r : ℝ} (ha : val a ≤ r)
    {k l i n : ℕ} (hi : k ≤ i) (hu : i < boundary k) (ht : i < 360)
    (hl : l ≤ n) (hb : n < boundary l) (hn : n < 360) :
    val (ratio a k l) ≤ r*coeff i/coeff n := by
  have hp := Panel.positive (table_ok l).1
  have hq := Panel.positive (table_ok k).1
  rw [coefficient_hit ht,coefficient_hit hn,stable hi hu,stable hl hb]
  exact (quot_le _ (val_pos.mp hp)).trans (div_le_div_of_nonneg_right
    ((down_le _ _).trans (mul_le_mul_of_nonneg_right ha hq.le)) hp.le)

def weakA (m : ℕ) := 0.831 * scale m^2
def strongA (m : ℕ) := 0.826 / scale m^6
def weakZ (m : ℕ) := down 831000000000 (falling (2*m))
def strongZ (m : ℕ) := down 826000000000 (rising (6*m))

theorem weak_pos (m : ℕ) : 0 < weakA m := by
  have := scale_pos m
  unfold weakA
  positivity

theorem strong_pos (m : ℕ) : 0 < strongA m := by
  have := scale_pos m
  unfold strongA
  positivity

theorem weak_le (m : ℕ) : val (weakZ m) ≤ weakA m := by
  refine (down_le _ _).trans ?_
  rw [weakA,show val 831000000000 = 0.831 by norm_num [val,unit],← scale_mul]
  exact mul_le_mul_of_nonneg_left (falling_range _).1 (by norm_num)

theorem strong_le (m : ℕ) : val (strongZ m) ≤ strongA m := by
  refine (down_le _ _).trans ?_
  rw [strongA,show val 826000000000 = 0.826 by norm_num [val,unit],← scale_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (rising_le _) (by norm_num)

end Clock
end Lieb
