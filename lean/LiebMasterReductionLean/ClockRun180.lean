module

public import LiebMasterReductionLean.ClockRuns

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000
theorem runs180 : runChecks 180 20 = true := by decide +kernel

end Clock
end Lieb
