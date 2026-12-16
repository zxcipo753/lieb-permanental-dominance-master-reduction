module

public import LiebMasterReductionLean.DiscountCurvature

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
variable {d w v t z u : ℝ}

theorem bregman (ht : 1 ≤ t) (hu : t ≤ 1.65) (hz : 0 < z) (hh : z ≤ 1.65)
    (u v : ℝ) :
    10/33*(v-u*t)^2 ≤
      v^2/z-u^2*t-2*u*(v-u*t)+u^2/(3*t^2)*(z^3-t^3) := by
  have hp : 0 < t := by linarith
  have h := cauchy (A:=v-u*z) (B:=u*(z-t)) hz
    (by positivity : 0 < 3*t^2/(z+2*t)) (remainder_cap ht hu hz hh)
  rw [show v-u*z+u*(z-t) = v-u*t by ring] at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem coefficient (ht : 1 ≤ t) (hf : 4.4*w^2 ≤ t^4) :
    4*((w/t)^2/(3*t^2)) ≤ 10/33 := by
  have : 0 < t := by linarith
  field_simp
  linarith only [hf]

def slope (d w : ℝ) :=
  let u := w/T d w
  2*u-u^2/(3*T d w^2)*slopeD d w

theorem support (hd : 0 ≤ d) (hw : 0 ≤ w) (hh : w ≤ 0.93)
    (hv : 0 ≤ v) (hl : v ≤ 0.93) :
    price d w + slope d w*(v-w) ≤ price d v := by
  let t := T d w
  let z := T d v
  let u := w/t
  have ht : 1 ≤ t := T_one d w
  have hp : 0 < t := T_pos d w
  have h := bregman ht (T_max hd hw hh) (T_pos d v) (T_max hd hv hl) u v
  have he : u*t = w := div_mul_cancel₀ _ hp.ne'
  have hf : u^2*t = w^2/t := by unfold u; field_simp
  have hc := coefficient ht (fourth hw hh ht (by rw [show t^3 = _ from T_cube d w]; exact D_ge d w))
  have h₁ := mul_le_mul_of_nonneg_left (D_increment d w v) (show 0 ≤ u^2/(3*t^2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg (v-w))
  rw [he,hf,T_cube,show t^3 = _ from T_cube d w] at h
  change w^2/t + (2*u-u^2/(3*t^2)*slopeD d w)*(v-w) ≤ v^2/T d v
  change 4*(u^2/(3*t^2))*(v-w)^2 ≤ _ at h₂
  linarith only [h,h₁,h₂]

theorem chord {l r m b : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l) (hr : r ≤ 0.93)
    (hh : l ≤ w) (ht : w ≤ r)
    (h₁ : price d l ≤ m*l+b) (h₂ : price d r ≤ m*r+b) :
    price d w ≤ m*w+b := by
  rcases (hh.trans ht).eq_or_lt with he|he
  · rwa [le_antisymm (ht.trans_eq he.symm) hh]
  have hw := hl.trans hh
  have hu := ht.trans hr
  have h₃ := (support hd hw hu hl (hh.trans hu)).trans h₁
  have h₄ := (support hd hw hu (hw.trans ht) hr).trans h₂
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hh)]

end WeakAxis
end Lieb
