module

public import LiebMasterReductionLean.PairSenders

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairScale
open Real
variable {s t w p L : ℝ}

theorem transfer (hs : 0 ≤ s) (hw : 0 ≤ w) (hu : w ≤ 1)
    (he : p ≤ phi s) (hp : p ≤ w^2/(1+2*w^2)^(1/3:ℝ)) :
    p*s ≤ w * phi s := by
  rcases le_total w (min s 1) with h|h
  · refine (mul_le_mul_of_nonneg_right hp hs).trans ?_
    have ht := mul_le_mul_of_nonneg_left (frac_mono hw h) (mul_nonneg hw hs)
    rw [phi]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  rcases le_total s 1 with h₁|h₁
  · rw [min_eq_left h₁] at h
    exact (mul_le_mul_of_nonneg_right he hs).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h (phi_nn hs))
  rw [min_eq_right h₁] at h
  rw [le_antisymm hu h] at hp ⊢
  refine (mul_le_mul_of_nonneg_right hp hs).trans_eq ?_
  rw [phi,min_eq_right h₁]
  ring

def rate (s : ℝ) := 85/6 * phi s / s

theorem rate_one (hs : 1 ≤ s) : 1+238/27 ≤ rate s := by
  have hh : 0 < s := zero_lt_one.trans_le hs
  rw [rate,phi,min_eq_right hs,mul_one,← mul_div_assoc,mul_div_right_comm,
    mul_div_cancel_right₀ _ hh.ne',le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,root_cube (by positivity)]
  norm_num

theorem rate_mid (hs : 0.1 ≤ s) (ht : s ≤ 1) : 1+s ≤ rate s := by
  have hh : 0 < s := by linarith
  rw [rate,phi,min_eq_left ht,← mul_div_assoc,← mul_assoc,mul_div_right_comm,
    mul_div_cancel_right₀ _ hh.ne',le_div_iff₀ (by positivity)]
  rcases le_total s 0.2 with h|h
  · have he : (1+2*s^2)^(1/3:ℝ) ≤ 1.1 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp
      rw [root_cube (by positivity)]
      nlinarith
    nlinarith
  have he : (1+2*s^2)^(1/3:ℝ) ≤ 1.5 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp
    rw [root_cube (by positivity)]
    nlinarith
  nlinarith

theorem rate_large (hs : 0.1 ≤ s) : 1 ≤ rate s := by
  rcases le_total s 1 with h|h
  · linarith [rate_mid hs h]
  linarith [rate_one h]

theorem mid_ratio (hs : 0.1 ≤ s) (ht : s ≤ 14) (hl : 1 ≤ L) :
    k s*s ≤ (L+k s)*(rate s-1) := by
  have hk := k_nonneg (show 0 ≤ s by linarith)
  rcases le_total s 1 with h|h
  · exact mul_le_mul (by linarith) (by linarith [rate_mid hs h]) (by linarith) (by linarith)
  rw [k_large (by linarith : 0.85 ≤ s)]
  nlinarith [rate_one h]

theorem geom_lower (hs : 0.1 ≤ s) (ht : s ≤ 14) (hl : 1 ≤ L)
    {a b z : ℝ} (htot : k s*s+(rate s-1)*z ≤ (a+b)/2)
    (hz : 0 ≤ z) (hg : (k s*s-z)^2 ≤ a*b) :
    (L+k s+k s*s)^2 ≤ (L+k s+a)*(L+k s+b) := by
  have hn : 0 ≤ L+k s := by linarith [k_nonneg (show 0 ≤ s by linarith)]
  linarith only [mul_le_mul_of_nonneg_right (mid_ratio hs ht hl) hz,
    mul_le_mul_of_nonneg_left htot hn,hg,sq_nonneg z]

theorem geom_tail (hs : 14 ≤ s) (hl : 1 ≤ L) (hu : L ≤ 1.415)
    {a b z : ℝ} (htot : k s*s+(rate s-1)*z ≤ (a+b)/2)
    (hz : 0 ≤ z) (hg : (k s*s-z)^2 ≤ a*b) :
    9.6*(L+k s)*(k s*s) ≤ (L+k s+a)*(L+k s+b) := by
  rw [k_large (by linarith : 0.85 ≤ s)] at *
  have hn : 0 ≤ L+1.7 := by linarith
  have he : 1.7*s+7*z ≤ (a+b)/2 := by
    linarith only [htot,mul_le_mul_of_nonneg_right (rate_one (show 1 ≤ s by linarith)) hz,hz]
  have hf : 48*(L+1.7) ≤ 6.4*(1.7*s) := by linarith
  linarith only [hg,sq_nonneg (1.7*s-z-7*(L+1.7)),mul_le_mul_of_nonneg_left he hn,
    mul_le_mul_of_nonneg_right hf hn]

end PairScale
end Lieb
