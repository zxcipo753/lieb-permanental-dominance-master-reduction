module

public import LiebMasterReductionLean.ClockJoint

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def runChecks (l : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => joint (l+k) && runChecks l k

theorem joint_from_run {l k : ℕ} (h : runChecks l k = true)
    {m : ℕ} (ha : l ≤ m) (hb : m < l+k) : joint m = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [runChecks,Bool.and_eq_true] at h
    by_cases he : m = l+k
    · exact he ▸ h.1
    exact ih h.2 (by omega)

end Clock
end Lieb
