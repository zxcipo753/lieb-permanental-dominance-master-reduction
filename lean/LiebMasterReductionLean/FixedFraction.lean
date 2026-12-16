module

public import LiebMasterReductionLean.FixedCorners

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open Resolvent

def ticks : ℕ := 1000000000000
def ilo (x : ℤ) (n : ℕ) : ℤ :=
  let z := cf x.toNat ticks (0,1) 0 n
  ↑(ticks*z.1/z.2)
def ihi (x : ℤ) (n : ℕ) : ℤ :=
  let z := cf x.toNat ticks (1,1) 0 n
  ↑(ticks*z.1/z.2+1)
def clo (x : ℤ) (n : ℕ) : ℤ := x*ilo x n/unit

theorem ticks_val {x : ℤ} (hx : 0 ≤ x) : (ticks:ℝ) * val x = x.toNat := by
  rw [val,show (ticks:ℝ) = unit by norm_num [unit,ticks],mul_div_cancel₀ _ unit_pos.ne']
  exact_mod_cast (Int.toNat_of_nonneg hx).symm

theorem ticks_cast (x : ℕ) : (ticks:ℝ) * val x = x := by
  simpa using ticks_val (Int.natCast_nonneg x)

variable {x : ℤ}

theorem ilo_le (hx : 0 < x) (n : ℕ) : val (ilo x n) ≤ I (val x) := by
  have hp : 0 < ticks := by decide
  exact lower x.toNat ticks n (val_pos.mpr hx) (ticks_val hx.le) hp (ticks_cast _) hp
    (Nat.div_mul_le_self _ _)

theorem le_ihi (hx : 0 < x) (n : ℕ) : I (val x) ≤ val (ihi x n) := by
  have hp : 0 < ticks := by decide
  have hh := cf_pos x.toNat hp (a:=(1,1)) (by decide) 0 n
  refine upper x.toNat ticks n (val_pos.mpr hx) (ticks_val hx.le) hp (ticks_cast _) hp ?_
  rw [add_mul,one_mul]
  exact (Nat.lt_div_mul_add hh).le

theorem mul_val_le (x y : ℤ) : val (x*y/unit) ≤ val x * val y := by
  have h := (div_bounds (x*y) unit_z).1
  rw [val,val,val,← mul_div_mul_comm,← div_div,← Int.cast_mul]
  exact div_le_div_of_nonneg_right h unit_pos.le

theorem clo_le (hx : 0 < x) (n : ℕ) : val (clo x n) ≤ C (val x) :=
  (mul_val_le _ _).trans (mul_le_mul_of_nonneg_left (ilo_le hx n) (val_pos.mpr hx).le)

end Fixed
end Lieb
