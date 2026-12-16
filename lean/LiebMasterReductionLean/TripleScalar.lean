module

public import LiebMasterReductionLean.LinkedRemoval
public import LiebMasterReductionLean.QuartetMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

variable {x y z d : ℝ}

theorem small_root (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : d^2 ≤ x*y*z) (hd : x+y+z+2*d ≤ 1) : d ≤ 1/8 := by
  by_contra! h
  have ht := Four.amgm hx hy hz
  linarith only [ht,he,pow_le_pow_left₀ (add_nonneg (add_nonneg hx hy) hz)
    (by linarith only [hd,h] : x+y+z ≤ 3/4) 3,
    pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]

theorem ordered (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (hu : x ≤ 1)
    (he : d^2 ≤ x*y*z) (hd : x+y+z+2*d ≤ 1) (hp : 0 < d) :
    0 ≤ x*y+y*z+z*x-2*(x+y+z)*d+4*d^2-x*y*z := by
  have hh : d^2 ≤ x^3 :=
    he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hxy hx) hxz hz (by positivity)).trans_eq
      (by ring))
  have hk : 2*d ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx
    linarith only [hh,mul_le_mul_of_nonneg_left (small_root hx hy hz he hd) (sq_nonneg d)]
  have hpos : 0 < x := by linarith
  let m := √x
  have hm : 0 ≤ m := sqrt_nonneg _
  have hm' : m ≤ 1 := sqrt_le_one.mpr hu
  have hm2 : m^2 = x := sq_sqrt hx
  have hm3 : d ≤ m*x := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,hm2]
    linarith only [hh]
  have hs : 2*d ≤ m*(y+z) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow m,hm2]
    linarith only [he,mul_nonneg hx (sq_nonneg (y-z))]
  have ht : 0 ≤ 2*m*x+(1-3*m)*d := by
    linarith only [hm3,mul_nonneg (sub_nonneg.mpr hm') hp.le]
  apply nonneg_of_mul_nonneg_right _ hpos
  have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm') hp.le) ht
  have hb := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)
  have hc := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hk)) (sub_nonneg.mpr hs)
  linear_combination ha + hb + hc -
    (2*d*x-3*d^2-(x-2*d)*(y+z)) * hm2

theorem triangle (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : x ≤ 1) (hv : y ≤ 1) (hw : z ≤ 1) (he : d^2 ≤ x*y*z)
    (hd : x+y+z+2*d ≤ 1) : 0 ≤ x*y+y*z+z*x-2*(x+y+z)*d+4*d^2-x*y*z := by
  rcases le_or_gt d 0 with h|h
  · linarith only [mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hw),mul_nonneg hy hz,
      mul_nonneg hz hx,mul_nonpos_of_nonneg_of_nonpos (add_nonneg (add_nonneg hx hy) hz) h,
      sq_nonneg d]
  rcases le_total x y with h₁|h₁
  · rcases le_total y z with h₂|h₂
    · linarith only [ordered hz hx hy (h₁.trans h₂) h₂ hw (by linarith only [he] : d^2 ≤ z*x*y)
        (by linarith only [hd]) h]
    linarith only [ordered hy hz hx h₂ h₁ hv (by linarith only [he] : d^2 ≤ y*z*x)
      (by linarith only [hd]) h]
  rcases le_total x z with h₂|h₂
  · linarith only [ordered hz hx hy h₂ (h₁.trans h₂) hw (by linarith only [he] : d^2 ≤ z*x*y)
      (by linarith only [hd]) h]
  exact ordered hx hy hz h₁ h₂ hu he hd h

end Three
end Lieb
