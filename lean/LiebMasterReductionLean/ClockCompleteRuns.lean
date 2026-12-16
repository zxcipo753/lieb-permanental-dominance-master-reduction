module

public import LiebMasterReductionLean.ClockRun0
public import LiebMasterReductionLean.ClockRun20
public import LiebMasterReductionLean.ClockRun40
public import LiebMasterReductionLean.ClockRun60
public import LiebMasterReductionLean.ClockRun80
public import LiebMasterReductionLean.ClockRun100
public import LiebMasterReductionLean.ClockRun120
public import LiebMasterReductionLean.ClockRun140
public import LiebMasterReductionLean.ClockRun160
public import LiebMasterReductionLean.ClockRun180
public import LiebMasterReductionLean.ClockRun200
public import LiebMasterReductionLean.ClockRun220
public import LiebMasterReductionLean.ClockRun240
public import LiebMasterReductionLean.ClockRun260
public import LiebMasterReductionLean.ClockRun280
public import LiebMasterReductionLean.ClockRun300
public import LiebMasterReductionLean.ClockRun320
public import LiebMasterReductionLean.ClockRun340

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
set_option maxHeartbeats 1000000 in
theorem all_runs (m : ℕ) (hm : m ≤ 360) : joint m = true := by
  by_cases h0 : m < 20
  · exact joint_from_run runs0 (by omega) (by omega)
  by_cases h20 : m < 40
  · exact joint_from_run runs20 (by omega) (by omega)
  by_cases h40 : m < 60
  · exact joint_from_run runs40 (by omega) (by omega)
  by_cases h60 : m < 80
  · exact joint_from_run runs60 (by omega) (by omega)
  by_cases h80 : m < 100
  · exact joint_from_run runs80 (by omega) (by omega)
  by_cases h100 : m < 120
  · exact joint_from_run runs100 (by omega) (by omega)
  by_cases h120 : m < 140
  · exact joint_from_run runs120 (by omega) (by omega)
  by_cases h140 : m < 160
  · exact joint_from_run runs140 (by omega) (by omega)
  by_cases h160 : m < 180
  · exact joint_from_run runs160 (by omega) (by omega)
  by_cases h180 : m < 200
  · exact joint_from_run runs180 (by omega) (by omega)
  by_cases h200 : m < 220
  · exact joint_from_run runs200 (by omega) (by omega)
  by_cases h220 : m < 240
  · exact joint_from_run runs220 (by omega) (by omega)
  by_cases h240 : m < 260
  · exact joint_from_run runs240 (by omega) (by omega)
  by_cases h260 : m < 280
  · exact joint_from_run runs260 (by omega) (by omega)
  by_cases h280 : m < 300
  · exact joint_from_run runs280 (by omega) (by omega)
  by_cases h300 : m < 320
  · exact joint_from_run runs300 (by omega) (by omega)
  by_cases h320 : m < 340
  · exact joint_from_run runs320 (by omega) (by omega)
  exact joint_from_run runs340 (by omega) (by omega)

end Clock
end Lieb
