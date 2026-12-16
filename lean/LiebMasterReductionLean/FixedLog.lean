module

public import LiebMasterReductionLean.FixedRoot

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
theorem floor_div (x : ℤ) {y : ℤ} (hy : 0 < y) :
    val (x/y) ≤ (x:ℝ) / y / unit :=
  div_le_div_of_nonneg_right (div_bounds x hy).1 unit_pos.le

theorem ceil_div (x : ℤ) {y : ℤ} (hy : 0 < y) :
    (x:ℝ) / y / unit ≤ val (x/y+1) := by
  rw [val,Int.cast_add,Int.cast_one]
  exact div_le_div_of_nonneg_right (div_bounds x hy).2 unit_pos.le

/-- The hint is the lower endpoint of a bracket of width one unit for
the thirty-second root. The tests themselves use integer powers. -/
def logCheck (x a : ℤ) : Bool :=
  decide (unit ≤ a) && decide (a^32 ≤ x*unit^31) && decide (x*unit^31 ≤ (a+1)^32)

def logLo (a : ℤ) :=
  64*unit*(a-unit)*(3*(a+unit)^2+(a-unit)^2)/(3*(a+unit)^3)

def logHi (a : ℤ) :=
  32*(12*a*unit*(a-unit)+(a-unit)^3)/(6*a*(a+unit))+1

theorem logLo_bound {a : ℤ} (ha : unit ≤ a) :
    val (logLo a) ≤ 32 * Radial.cubicLog (val a) := by
  have h := unit_z.trans_le ha
  have hp := unit_z
  refine (floor_div _ (by positivity : 0 < 3*(a+unit)^3)).trans_eq ?_
  have hu := unit_pos
  have h₀ : (0:ℝ) < a := by exact_mod_cast h
  unfold Radial.cubicLog val
  push_cast
  field_simp
  ring

theorem logHi_bound {a : ℤ} (ha : unit ≤ a) :
    -32 * Discount.lower (val a)⁻¹ ≤ val (logHi a) := by
  have h := unit_z.trans_le ha
  have hp := unit_z
  refine le_trans (le_of_eq ?_) (ceil_div _ (by positivity : 0 < 6*a*(a+unit)))
  have hu := unit_pos
  have h₀ : (0:ℝ) < a := by exact_mod_cast h
  unfold Discount.lower val
  push_cast
  field_simp
  ring

theorem log_correct {x a : ℤ} (h : logCheck x a = true) :
    val (logLo a) ≤ log (val x) ∧ log (val x) ≤ val (logHi (a+1)) := by
  simp only [logCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,h₁⟩,h₂⟩ := h
  have hu := unit_pos
  have hp : 1 ≤ val a := val_unit ▸ val_le.mpr ha
  have hp' : unit ≤ a+1 := by omega
  have hq : 1 ≤ val (a+1) := val_unit ▸ val_le.mpr hp'
  have h₃ : val a ^ 32 ≤ val x := by
    unfold val
    rw [div_pow]
    field_simp
    rw [mul_comm x] at h₁
    exact_mod_cast h₁
  have h₄ : val x ≤ val (a+1) ^ 32 := by
    unfold val
    rw [div_pow]
    field_simp
    exact_mod_cast h₂
  exact ⟨Radial.log_lo _ hp h₃ (logLo_bound ha),
    Radial.log_hi _ hq ((pow_pos (zero_lt_one.trans_le hp) 32).trans_le h₃)
      h₄ (logHi_bound hp')⟩

end Fixed
end Lieb
