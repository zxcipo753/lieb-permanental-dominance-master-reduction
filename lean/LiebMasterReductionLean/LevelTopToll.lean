module

public import LiebMasterReductionLean.LevelToll

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Toll
open Real
variable {w a b z r : ℝ}

theorem savings (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 1.2 ≤ a) (he : z^2 = 1+w^2*(a^2-1)) :
    z ≤ w*a+1-w-0.1*w*(1-w) := by
  have hn := mul_nonneg hw (sub_nonneg.mpr hu)
  have hl : w*a+1-w ≤ a := by nlinarith
  have hd : z ≤ w*a+1-w := by
    have hh : z^2 ≤ (w*a+1-w)^2 := by
      linarith only [he,mul_nonneg hn (show 0 ≤ a-1 by linarith)]
    exact le_of_sq_le_sq hh (by nlinarith)
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2*a)
  linarith only [he,mul_nonneg hn (show 0 ≤ 2*(a-1)-0.2*a by linarith),
    mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2*a-((w*a+1-w)+z) by linarith)]

theorem mix (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : (a-b)^2 ≤ 0.1) (hz : 0 < z) (he : z ≤ w*a+(1-w)*b-0.1*w*(1-w)) :
    log z ≤ w*log a+(1-w)*log b := by
  have hn := mul_nonneg hw (sub_nonneg.mpr hu)
  have hl : 1 ≤ w*b+(1-w)*a := by
    linarith only [mul_le_mul_of_nonneg_left hb hw,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)]
  apply harmonic hw hu (by linarith) (by linarith) hz
  refine (mul_le_mul_of_nonneg_right he (zero_le_one.trans hl)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd hn,mul_le_mul_of_nonneg_left hl hn]

theorem top (hw : 0 ≤ w) (hu : w ≤ 1) (hr : 0.831^2 ≤ r) :
    log (√(1+w^2*r^2)+(1-w)*0.7*r) ≤ w*A r+(1-w)*B r := by
  have hp : 0 ≤ r := by linarith
  have hz : 0 < √(1+w^2*r^2)+(1-w)*0.7*r :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by linarith) hp)
  have ha : 1.2 ≤ √(1+r^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)
  have h := savings (z:=√(1+w^2*r^2)) hw hu ha (by
    rw [Real.sq_sqrt (by positivity),he]; ring)
  rw [B,A]
  split
  next hr' =>
    have hl : 1+0.7*r-0.3 ≤ √(1+r^2) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (r-1),hp])
    have hh : √(1+r^2) ≤ 1+0.7*r+0.3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    refine mix hw hu (by linarith) (by linarith) ?_ hz (by linarith only [h])
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  next hr' =>
    rw [show w*log (√(1+r^2))+(1-w)*log (√(1+r^2)) = log (√(1+r^2)) by ring]
    have hh : 1+0.7*r ≤ √(1+r^2) := Real.le_sqrt_of_sq_le (by nlinarith)
    exact Real.log_le_log hz (by linarith only [h,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu),mul_nonneg hw (sub_nonneg.mpr hu)])

end Toll
end Lieb
