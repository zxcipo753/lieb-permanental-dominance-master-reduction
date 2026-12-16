module
import LiebMasterReductionLean
open Lieb Lieb.Reduction

example : QuinticFifthNorm := quintic_fifth_norm
example : AlternatingQuartic := alternating_quartic
example : UnsignedTwoPair := unsigned_two_pair
example : NestedCuts := nested_cuts
example : Dominance → SignedBlocks := necessity
example : EqualBlockReduction ↔ JointComparisons := master_iff_joint
example : JointComparisons ↔ PrimeComparisons := joint_iff_prime
example : EqualBlockReduction ↔ PrimeComparisons := master_iff_prime
