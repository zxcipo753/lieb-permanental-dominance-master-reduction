module

public import LiebMasterReductionLean.ClockCertified
public import LiebMasterReductionLean.LowSmallComplete
public import LiebMasterReductionLean.Threshold

/-!
# Unconditional proofs of Theorem 4.1 (`Lieb.NestedCuts`) and Theorem 1.3 (`Lieb.AlternatingQuartic`)

Combines `Clock.cuts_of_small` (Section 4.3 / Appendix B.1) with `Low.small_proved`
(Section 4.4 / Appendix B.2) to close `Lieb.NestedCuts` and `Lieb.AlternatingQuartic`
unconditionally using kernel-checked certificates.
-/

@[expose] public section
noncomputable section
namespace Lieb

/-- Theorem 4.1 (`NestedCuts`), proved unconditionally. -/
theorem nested_cuts : NestedCuts :=
  Clock.cuts_of_small Low.small_proved

/-- Theorem 1.3 (`AlternatingQuartic`), proved unconditionally. -/
theorem alternating_quartic : AlternatingQuartic :=
  alternating_of_nested nested_cuts

end Lieb
