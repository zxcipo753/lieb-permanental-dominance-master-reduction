module

public import LiebMasterReductionLean.ClockFits

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def falling (n : ℕ) : ℤ := (unit * 1000^n) / (1003^n)
def rising (n : ℕ) : ℤ := (unit * 1003^n) / (1000^n)

theorem falling_range (n : ℕ) :
    val (falling n) ≤ scale n ∧ scale n ≤ val (falling n + 1) := by
  have h : 0 < (1003:ℤ)^n := by positivity
  have he : ((unit*1000^n : ℤ) : ℝ) / ((1003^n : ℤ) : ℝ) / unit = scale n := by
    rw [scale,show ρ = (1000:ℝ)/1003 by norm_num [ρ],div_pow]
    have := unit_pos
    push_cast
    field_simp
  exact ⟨(floor_div _ h).trans_eq he,he.ge.trans (ceil_div _ h)⟩

theorem falling_nn (n : ℕ) : 0 ≤ val (falling n) := by
  rw [val_nonneg,falling]
  have := unit_z
  positivity

theorem rising_le (n : ℕ) : val (rising n) ≤ (scale n)⁻¹ := by
  refine (floor_div _ (by positivity : 0 < (1000:ℤ)^n)).trans_eq ?_
  rw [scale,show ρ = (1000:ℝ)/1003 by norm_num [ρ],div_pow,inv_div]
  have := unit_pos
  push_cast
  field_simp

theorem scale_mul (n m : ℕ) : scale (n*m) = scale m ^ n := by rw [scale,scale,mul_comm,pow_mul]

def tick (n : ℕ) := falling (5*n)
theorem tick_bounds (n : ℕ) :
    val (tick n) ≤ survive n ∧ survive n ≤ val (tick n+1) := by
  have h := falling_range (5*n)
  rw [scale_mul] at h
  exact h

theorem mass_sub (n : ℕ) : mass n = survive n - survive (n+1) := by
  rw [mass,survive_add,show survive 1 = ρ^5 by rw [survive,scale,pow_one]]
  ring

theorem mass_interval {l h : ℕ} (hl : l ≤ h) :
    ∑ n ∈ Finset.Ico l h, mass n = survive l - survive h := by
  simp only [mass_sub]
  simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun n => -survive n) hl

def clockSpan (l h : ℕ) : Range := ⟨tick l - (tick h + 1),tick l + 1 - tick h⟩
theorem span_bounds (l h : ℕ) : (clockSpan l h).holds (survive l-survive h) := by
  simp only [clockSpan,Range.holds,val_sub]
  exact ⟨sub_le_sub (tick_bounds l).1 (tick_bounds h).2,
    sub_le_sub (tick_bounds l).2 (tick_bounds h).1⟩

end Clock
end Lieb
