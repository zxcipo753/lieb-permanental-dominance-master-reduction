module
import LiebMasterReductionLean.FixedRoot
open Equiv Matrix Lieb
open scoped ComplexOrder Classical

open Fixed
set_option maxRecDepth 5000
set_option maxHeartbeats 20000000
def testGrid (i : ℕ) : Bool :=
  let x : Form := ⟨unit+i,unit/20,unit/10,0⟩
  let k := x*(pt (unit/2)+x)
  let h := (pt unit + x*k).reciprocal
  let g := (x*k+h)*pt (unit/10)
  rectCheck g (pt unit) (pt 1) (pt 2) ⟨unit/20,unit/20,unit/20,unit/20⟩
def casesGrid : ℕ → Bool
  | 0 => true
  | n+1 => testGrid n && casesGrid n
example : casesGrid 100 = true := by decide +kernel

