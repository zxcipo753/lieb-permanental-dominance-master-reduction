module

public import LiebMasterReductionLean.ClockTopCases
public import LiebMasterReductionLean.ClockTopRay
public import LiebMasterReductionLean.ClockCompleteRuns
public import LiebMasterReductionLean.ClockPayment
public import LiebMasterReductionLean.SubpackInduction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
theorem paid : plan.Paid := by
  refine ⟨?_,cross_of_joint all_runs⟩
  intro x hx r hr
  rcases lt_or_ge r 4 with hh|hh
  · exact atlas_covers hx (by linarith) hh atlas_verified
      ((show val 690561000000 = 0.831^2 by norm_num [val,unit]).le.trans hr)
  exact top_ray hx hh

theorem certified : Levels.Certified := ⟨plan,fits,paid⟩

theorem cuts_of_small (h : Subpack.Small) : NestedCuts := Subpack.nested certified h

end Clock
end Lieb
