module
import LiebMasterReductionLean.ResolventFraction
open Equiv Matrix Lieb
open scoped ComplexOrder Classical

open Resolvent
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def testCalc (n l : ℕ) : Bool :=
  let a := cf (10000000000 + n) 10000000000 (0,1) 0 l
  2*a.1 > a.2
def testRange (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testCalc n l && testRange l n
#time in
example : testRange 6 10 = true := rfl
#time in
example : testRange 25 10 = true := rfl

