module

public import LiebMasterReductionLean.ChartA
public import LiebMasterReductionLean.ChartB
public import LiebMasterReductionLean.ChartC
public import LiebMasterReductionLean.ChartD
public import LiebMasterReductionLean.ChartE
public import LiebMasterReductionLean.ChartF
public import LiebMasterReductionLean.ChartG
public import LiebMasterReductionLean.ChartH
public import LiebMasterReductionLean.ChartI
public import LiebMasterReductionLean.ChartJ
public import LiebMasterReductionLean.ChartK
public import LiebMasterReductionLean.ChartL
public import LiebMasterReductionLean.ChartM
public import LiebMasterReductionLean.ChartN
public import LiebMasterReductionLean.WeakTail

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
/-- The fourteen slabs meet at closed endpoints and cover the full
transition range. Every leaf uses the original admissibility conditions. -/
theorem subdivision : Box.covered ⟨100000000000,860000000000,0,350000000000,0,3000000000000⟩ :=
  (Box.divide (b:=⟨100000000000,860000000000,0,350000000000,0,3000000000000⟩) .s 600000000000
    (Box.divide (b:=⟨100000000000,600000000000,0,350000000000,0,3000000000000⟩) .s 200000000000
    (Box.divide (b:=⟨100000000000,200000000000,0,350000000000,0,3000000000000⟩) .s 125000000000
    Charts.chartA
    (Box.divide (b:=⟨125000000000,200000000000,0,350000000000,0,3000000000000⟩) .s 150000000000
    Charts.chartB
    Charts.chartC))
    (Box.divide (b:=⟨200000000000,600000000000,0,350000000000,0,3000000000000⟩) .s 400000000000
    (Box.divide (b:=⟨200000000000,400000000000,0,350000000000,0,3000000000000⟩) .s 300000000000
    Charts.chartD
    Charts.chartE)
    (Box.divide (b:=⟨400000000000,600000000000,0,350000000000,0,3000000000000⟩) .s 500000000000
    Charts.chartF
    Charts.chartG)))
    (Box.divide (b:=⟨600000000000,860000000000,0,350000000000,0,3000000000000⟩) .s 775000000000
    (Box.divide (b:=⟨600000000000,775000000000,0,350000000000,0,3000000000000⟩) .s 700000000000
    Charts.chartH
    (Box.divide (b:=⟨700000000000,775000000000,0,350000000000,0,3000000000000⟩) .s 750000000000
    Charts.chartI
    Charts.chartJ))
    (Box.divide (b:=⟨775000000000,860000000000,0,350000000000,0,3000000000000⟩) .s 825000000000
    (Box.divide (b:=⟨775000000000,825000000000,0,350000000000,0,3000000000000⟩) .s 800000000000
    Charts.chartK
    Charts.chartL)
    (Box.divide (b:=⟨825000000000,860000000000,0,350000000000,0,3000000000000⟩) .s 850000000000
    Charts.chartM
    Charts.chartN))))

theorem corrected (s L c d r u v : ℝ) (h : Data s L c d r u v) : Success s L c d r u v := by
  rcases le_total 3 r with hr|hr
  · exact Or.inl (tail h hr)
  refine subdivision ?_ h
  change val 100000000000 ≤ s ∧ s ≤ val 860000000000 ∧ val 0 ≤ d ∧
    d ≤ val 350000000000 ∧ val 0 ≤ r ∧ r ≤ val 3000000000000
  norm_num [val,unit]
  exact ⟨by linarith only [h.lo],by linarith only [h.hi],h.dp.le,
    by linarith only [h.cap],h.hr,hr⟩

end Fixed
end Lieb
