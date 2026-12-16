module

public import LiebMasterReductionLean.ClockPhases
public import LiebMasterReductionLean.ClockSuffix

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def earlyEntry (m : ℕ) := ((early m).run (360-m)).add (suffixEntry m)

theorem early_covers (m : ℕ) :
    (earlyEntry (min m 360)).Covers (response m 0 (weakA m)) 0 360 :=
  Entry.joined (Nat.zero_le _) (Nat.sub_le _ _)
    (Stepper.sound (Nat.sub_le _ _) (early_valid m))
    (suffix_covers (min_le_left _ _) (min_le_right _ _))

def discounted (m : ℕ) (w : ℤ) := down (down 988000000000 w) (rising (3*m))

def good (m : ℕ) (w d : Entry) : Bool :=
  let c := discounted m w.base
  decide (0 < w.base) && decide (190000000000 ≤ w.slope) &&
    decide (200000000000 ≤ c) && decide (399000000000 ≤ c+d.base) &&
    decide (500000000000 ≤ c+d.slope)

def joint (m : ℕ) := good m (earlyEntry m).total (lateEntry m).total

theorem discounted_le {w : ℤ} (hw : 0 < w) {k m : ℕ} (hm : k ≤ m) :
    val (discounted k w) ≤ 0.988*val w/scale m^3 := by
  have hp := val_pos.mpr hw
  have hr : 0 ≤ val (rising (3*k)) := by
    rw [val_nonneg,rising]
    have := unit_z
    positivity
  refine (down_le _ _).trans
    ((mul_le_mul_of_nonneg_right (down_le _ _) hr).trans ?_)
  rw [show val 988000000000 = 0.988 by norm_num [val,unit],div_eq_mul_inv,← scale_mul]
  exact mul_le_mul_of_nonneg_left ((rising_le _).trans
    (inv_anti₀ (scale_pos _) (scale_le (by omega : 3*k ≤ 3*m)))) (by positivity)

end Clock
end Lieb
