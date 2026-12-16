module

public import LiebMasterReductionLean.FixedComplete

@[expose] public section
namespace Lieb

/-- Theorem 1.4. The unsigned two-pair chain holds for all positive
packet counts and all positive semidefinite inputs, including singular ones. -/
theorem unsigned_two_pair : UnsignedTwoPair := WeakAxis.unsigned Fixed.corrected

end Lieb
