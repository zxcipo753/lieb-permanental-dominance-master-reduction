module

public import LiebMasterReductionLean.LevelToll

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Toll
open Real
variable {r L C D E : ℝ}

theorem covers_log (h : 1 ≤ L) : log L ≤ V L := by
  have hh : log 3.5 ≤ 1.27 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.27:ℝ)) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hp : 0 < L := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < L/3.5 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  rw [show (3.5:ℝ) = 7/2 by norm_num] at ht hh
  unfold V
  linarith only [ht,hh]

theorem covers_small (h : 1 ≤ L) : log (1+0.49*L) ≤ V L := by
  have hp := zero_lt_one.trans_le h
  by_cases hu : L ≤ 2
  · have hl : (L-1)/2 ≤ log L := by
      have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at ht
      have hh : L⁻¹ ≤ 1-(L-1)/2 := by
        rw [inv_le_iff_one_le_mul₀ hp]
        nlinarith
      linarith only [ht,hh]
    have ht := Real.log_le_sub_one_of_pos (show 0 < (1+0.49*L)/1.49 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at ht
    have hs : log 1.49 ≤ 0.399 := by
      refine (upper_log (by norm_num : (1:ℝ) ≤ 1.49)).trans ?_
      norm_num
    rw [show (1.49:ℝ) = 149/100 by norm_num] at ht hs
    unfold V
    linarith only [h,hl,ht,hs]
  exact (Real.log_le_log (by positivity) (by linarith : 1+0.49*L ≤ L)).trans (covers_log h)

theorem covers_B (h : 1 ≤ L) (hr : 0 ≤ r) (hu : r ≤ 0.7*L) : B r ≤ V L := by
  rw [B]
  split
  · exact (Real.log_le_log (by positivity) (by linarith : 1+0.7*r ≤ 1+0.49*L)).trans (covers_small h)
  next hl =>
    have he : √(1+r^2) ≤ L := Real.sqrt_le_iff.mpr
      ⟨by linarith, by nlinarith [sq_le_sq₀ hr (by linarith : 0 ≤ 0.7*L) |>.mpr hu]⟩
    exact (Real.log_le_log (by positivity) he).trans (covers_log h)

theorem covers_single (h : 1 ≤ L) : 0.399 ≤ V L := by
  unfold V
  linarith only [h,Real.log_nonneg h]

theorem allowance (h : 1 ≤ L) (hc : 0.2 ≤ C) (hd : 0.399 ≤ C+D) (he : 0.5 ≤ C+E) :
    V L ≤ L*C+D+E*log L := by
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)
  unfold V
  linarith only [hd,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right he (Real.log_nonneg h)]

end Toll
end Lieb
