module

public import LiebMasterReductionLean.RadialPanelsA
public import LiebMasterReductionLean.RadialPanelsB
public import LiebMasterReductionLean.RadialPanelsC
public import LiebMasterReductionLean.RadialPanelsD

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
theorem on_grid {L s : ℝ} (hl : 1 ≤ L) (hu : L ≤ 1.415) (hs : 0.86 ≤ s) (ht : s ≤ 14) :
    PairScale.B s ≤ floor L s := by
  rcases le_total s 1 with h|h
  · rcases le_total L 1.10375 with l|l
    · rcases le_total s 0.93 with v|v
      · rcases le_total L 1.05187 with u|u
        · exact panel00 hl u hs v
        exact panel01 u l hs v
      exact panel02 hl l v h
    rcases le_total L 1.2075 with u|u
    · exact panel03 l u hs h
    exact panel04 u hu hs h
  rcases le_total s 1.125 with u|h0
  · exact panel05 hl hu h u
  rcases le_total s 1.25 with u|h1
  · exact panel06 hl hu h0 u
  rcases le_total s 1.5 with u|h2
  · exact panel07 hl hu h1 u
  rcases le_total s 1.75 with u|h3
  · exact panel08 hl hu h2 u
  rcases le_total s 2 with u|h4
  · exact panel09 hl hu h3 u
  rcases le_total s 2.5 with u|h5
  · exact panel10 hl hu h4 u
  rcases le_total s 3 with u|h6
  · exact panel11 hl hu h5 u
  rcases le_total s 3.5 with u|h7
  · exact panel12 hl hu h6 u
  rcases le_total s 4 with u|h8
  · exact panel13 hl hu h7 u
  rcases le_total s 5 with u|h9
  · exact panel14 hl hu h8 u
  rcases le_total s 7.25 with u|h10
  · exact panel15 hl hu h9 u
  rcases le_total s 9.5 with u|h11
  · exact panel16 hl hu h10 u
  exact panel17 hl hu h11 ht

end Radial
end Lieb
