module

public import LiebMasterReductionLean.ClockTailSum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
theorem split_long : scale 320 = scale 160 ^ 2 ∧ scale 360 = scale 180 ^ 2 := by
  constructor
  · rw [show 320 = 160+160 by decide,scale_add,sq]
  rw [show 360 = 180+180 by decide,scale_add,sq]

set_option maxHeartbeats 1400000 in
theorem low_cost : -0.04754 ≤ survive 360 * low.total := by
  simp only [Limits.total,Limits.band,Ramp.total,cost,survive,split_long.1,split_long.2]
  norm_num [scale,ρ,low,secant]

set_option maxHeartbeats 1400000 in
theorem high_cost : -0.06283 ≤ survive 360 * high.total := by
  simp only [Limits.total,Limits.band,Ramp.total,cost,survive,split_long.1,split_long.2]
  norm_num [scale,ρ,high,secant]

def lower (x : ℝ) := mix x (-0.04754) (-0.06283)

theorem lower_le {x : ℝ} (hx : validShape x) :
    lower x ≤ survive 360 * mix x low.total high.total := by
  refine (blend_le (normalized hx) low_cost high_cost).trans_eq ?_
  unfold mix blend
  ring

end Far

end Clock
end Lieb
