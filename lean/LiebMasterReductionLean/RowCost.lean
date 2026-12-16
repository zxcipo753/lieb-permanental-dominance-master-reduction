module

public import LiebMasterReductionLean.RootGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Real

theorem log_three_halves : log 3 - log 2 ≤ 0.406 := by
  rw [← Real.log_div (by norm_num) (by norm_num),log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.406) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

variable {r s a : ℝ}

theorem low_cost (hr : 0 ≤ r) (hs : r ≤ s) (hu : s ≤ 1) (ha : a ≤ 2.49) :
    log (1+r^2)/2 - 1/2 ≤ 0.52 + a*(log (2+s)-log 3) := by
  have hn := hr.trans hs
  have ht := Reveal.log_tangent (by norm_num : 0 < (2:ℝ)) (by positivity : 0 < 2+s)
  have hh : 2/(2+s) ≤ 1-s/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hu,hn]
  have hm := Real.log_le_log (by positivity : 0 < 2+s) (by linarith : 2+s ≤ 3)
  have he := log_le_sub_one_of_pos (by positivity : 0 < 1+r^2)
  linarith only [ht,hh,he, log_three_halves,hn, pow_le_pow_left₀ hr hs 2,
    mul_le_mul_of_nonneg_left hu hn, mul_le_mul_of_nonpos_right ha (sub_nonpos.mpr hm)]

theorem middle_cost (hr : 0 ≤ r) (hs : r ≤ s^2) (hl : 0.95 ≤ s)
    (hu : s ≤ 1) (ha : a ≤ 2.49) :
    log (1+r^2)/2 + 1/6 ≤ 0.52 + a*(log (2+s)-log 3) := by
  have hn : 0 ≤ s := by linarith
  have ht := Reveal.log_tangent (by norm_num : 0 < (3:ℝ)) (by positivity : 0 < 2+s)
  have hh : 3/(2+s) ≤ 1+0.34*(1-s) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl),hu]
  have hm := Real.log_le_log (by positivity : 0 < 2+s) (by linarith : 2+s ≤ 3)
  have he := Reveal.log_tangent (by positivity : 0 < 1+r^2) (by norm_num : (0:ℝ)<2)
  have h₄ : s^4 - 1 ≤ 3.6*(s-1) := by
    have hf : 3.6 ≤ 1+s+s^2+s^3 := by
      linarith only [hl,pow_le_pow_left₀ (by norm_num) hl 2,pow_le_pow_left₀ (by norm_num) hl 3]
    linarith only [mul_le_mul_of_nonpos_right hf (sub_nonpos.mpr hu)]
  linarith only [ht,hh,he,Five.log_two,hu,h₄,pow_le_pow_left₀ hr hs 2,
    mul_le_mul_of_nonpos_right ha (sub_nonpos.mpr hm)]

theorem high_cost (hr : 0 ≤ r) (hs : r ≤ s) (hu : 1 ≤ s) (ha : 2 ≤ a) :
    log (1+r^2)/2 + 1/6 ≤ 0.52 + a*(log (2+s)-log 3) := by
  have hn := hr.trans hs
  have hx := sub_nonneg.mpr hu
  have hh : 3^4*(1+r^2) ≤ 2*(2+s)^4 := by
    linarith only [pow_le_pow_left₀ hr hs 2, hx, sq_nonneg (s-1),pow_nonneg hx 3,pow_nonneg hx 4]
  have ht := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by linarith : 3 ≤ 2+s)
  linarith only [ht,Five.log_two,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hm)]

def rebate (s : ℝ) : ℝ := if 0.95 ≤ s then 1/6 else -(1/2)

theorem row_cost (hr : 0 ≤ r) (hs : r ≤ s) (hv : r ≤ s^2) (ha : 2 ≤ a) (hb : a ≤ 2.49) :
    log (1+r^2)/2 + rebate s ≤ 0.52 + a*(log (2+s)-log 3) := by
  rw [rebate]
  split
  next h =>
    rcases le_total s 1 with he|he
    · exact middle_cost hr hv h he hb
    · exact high_cost hr hs he ha
  next h =>
    rw [← sub_eq_add_neg]
    exact low_cost hr hs (by linarith) hb

end Route
end Lieb
