module

public import LiebMasterReductionLean.AxisOverlap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

variable {s t : ℝ}

def G (s : ℝ) (i : Fin d) :=
  if s ≤ 0 then a.f i else min (a.f i) (2 * a.f i ^ 2 / s)

def E (s : ℝ) (i : Fin d) := if a.f i = 0 then 0 else max (a.f i) (s / 2)

theorem G_nn (s : ℝ) (i : Fin d) : 0 ≤ a.G s i := by
  rw [G]
  split
  · exact a.nn _
  next h => exact le_min (a.nn _) (div_nonneg (by positivity) (le_of_not_ge h))

theorem G_le (s : ℝ) (i : Fin d) : a.G s i ≤ a.f i := by
  rw [G]
  split
  · exact le_rfl
  exact min_le_left _ _

theorem clip_le (hs : 0 ≤ s) (i : Fin d) : s * a.G s i ≤ 2 * a.f i ^ 2 := by
  rw [G]
  split
  next h => rw [le_antisymm h hs,zero_mul]; positivity
  next h =>
    rw [mul_comm]
    exact (le_div_iff₀ (lt_of_not_ge h)).mp (min_le_right _ _)

theorem E_nn (s : ℝ) (i : Fin d) : 0 ≤ a.E s i := by
  rw [E]
  split
  · exact le_rfl
  exact le_max_of_le_left (a.nn i)

theorem E_le (hs : s ≤ 0.1) (i : Fin d) : a.E s i ≤ 1 := by
  rw [E]
  split
  · exact zero_le_one
  exact max_le (a.cap _) (by linarith)

theorem factor_le (s : ℝ) (i : Fin d) : a.f i ^ 2 ≤ a.G s i * a.E s i := by
  by_cases h : a.f i = 0
  · simp [E,h]
  rw [E,ite_eq_right h,G]
  have he : a.f i ^ 2 ≤ a.f i * max (a.f i) (s/2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (a.nn _)
  split
  · exact he
  next hs =>
    have hs' := lt_of_not_ge hs
    rw [min_mul_of_nonneg _ _ (le_max_of_le_left (a.nn i))]
    refine le_min he ?_
    calc
      _ = (2*a.f i ^ 2 / s) * (s / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end Spectrum
end PairAxes
end Lieb
