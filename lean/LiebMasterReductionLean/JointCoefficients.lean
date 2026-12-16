module

public import LiebMasterReductionLean.JointSupport

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Resolvent
variable {A t l u p q : ℝ}

theorem slope_upper (ha : 0 < A) (ht : 0 < t) (he : A ≠ t)
    (hu : I A ≤ u) (hp : p ≤ I t) (hq : I t ≤ q) :
    slope A t ≤ (A^2*u-A*t*p-(A-t)+A*q-t*p)/(A-t)^2 := by
  have hk := K_diff ha ht
  rw [C,C] at hk
  have hh := slope_value ha ht
  rw [le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
  linarith only [congrArg (fun z => (A-t)*z) hh,congrArg (fun z => A*z) hk,
    mul_le_mul_of_nonneg_left hu (sq_nonneg A),mul_le_mul_of_nonneg_left hp (mul_pos ha ht).le,
    mul_le_mul_of_nonneg_left hq ha.le,mul_le_mul_of_nonneg_left hp ht.le]

theorem intercept_upper (ha : 0 < A) (ht : 0 < t) (he : A ≠ t)
    (hl : l ≤ I A) (hp : p ≤ I t) (hq : I t ≤ q) :
    t*(K A t-slope A t) ≤ t*((A-t)-A*p+t*q-t*A*l+t^2*q)/(A-t)^2 := by
  have hk := K_diff ha ht
  rw [C,C] at hk
  have hh := slope_value ha ht
  rw [le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
  linarith only [congrArg (fun z => t*(A-t)*z) hh,congrArg (fun z => t^2*z) hk,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ t^2*A by positivity),
    mul_le_mul_of_nonneg_left hp (mul_pos ht ha).le,
    mul_le_mul_of_nonneg_left hq (sq_nonneg t),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ t^3 by positivity)]

end Laplace
end Lieb
