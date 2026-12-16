module

public import LiebMasterReductionLean.TransitionStripsA
public import LiebMasterReductionLean.TransitionStripsB
public import LiebMasterReductionLean.TransitionStripsC

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s : ℝ}

theorem low (hl : 1 ≤ L) (hh : L ≤ 1.415) (hs : 0.1 ≤ s) (ht : s ≤ 0.74) :
    Good L s := by
  rcases le_total s 0.112 with u|h0
  · exact strip00 hl hh hs u
  rcases le_total s 0.128 with u|h1
  · exact strip01 hl hh h0 u
  rcases le_total s 0.148 with u|h2
  · exact strip02 hl hh h1 u
  rcases le_total s 0.174 with u|h3
  · exact strip03 hl hh h2 u
  rcases le_total s 0.207 with u|h4
  · exact strip04 hl hh h3 u
  rcases le_total s 0.25 with u|h5
  · exact strip05 hl hh h4 u
  rcases le_total s 0.305 with u|h6
  · exact strip06 hl hh h5 u
  rcases le_total s 0.37 with u|h7
  · exact strip07 hl hh h6 u
  rcases le_total s 0.44 with u|h8
  · exact strip08 hl hh h7 u
  rcases le_total s 0.5 with u|h9
  · exact strip09 hl hh h8 u
  rcases le_total s 0.59 with u|h10
  · exact strip10 hl hh h9 u
  rcases le_total s 0.66 with u|h11
  · exact strip11 hl hh h10 u
  rcases le_total s 0.705 with u|h12
  · exact strip12 hl hh h11 u
  rcases le_total s 0.73 with u|h13
  · exact strip13 hl hh h12 u
  exact strip14 hl hh h13 ht

end Transition
end Lieb
