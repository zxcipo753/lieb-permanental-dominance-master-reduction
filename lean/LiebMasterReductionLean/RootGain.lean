module

public import LiebMasterReductionLean.RootSlope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Real Panels

theorem cubic_support {w : ℝ} (hw : 0 < w) (hu : w ≤ 3/5) :
    163/2700 + 113/900 * log (3*w) ≤ correction w := by
  have he := log_le_sub_one_of_pos (by positivity : 0 < 3*w)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hu 2) (pow_nonneg hw.le 3)
  unfold correction
  linarith only [he,hh,pow_nonneg hw.le 3,sq_nonneg (w-1/3),
    mul_nonneg hw.le (sq_nonneg (w-1/3))]

theorem root_gain {x v : ℝ} (hl : 0.7825 ≤ x) (hu : x ≤ 1) (hv : x ≤ v) :
    0.13 + (alpha x/4) * (log (x*(1+v)) - log 3) ≤ phi v - x*J v + log x := by
  have hx : 0 < x := by linarith
  have hp := hx.trans_le hv
  have hs := supportJ (by norm_num : (0:ℝ) < 2) hp
  unfold remainderJ at hs
  rw [show (1:ℝ)+2 = 3 by norm_num] at hs
  have ht := phi_large hp.le
  unfold floorLarge at ht
  have he := cubic_support (by positivity : 0 < 1/(1+v))
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hl,hv]))
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by positivity),
    Real.log_one,zero_sub] at he
  unfold alpha
  rw [Real.log_mul hx.ne' (by positivity)]
  linarith only [log_three.1,slope_bounds.2.2.2,intercept hl hu,he,ht,
    mul_le_mul_of_nonneg_left hs hx.le]

theorem packet_gain {x s : ℝ} {v : Fin 4 → ℝ}
    (hl : 0.7825 ≤ x) (hu : x ≤ 1) (hv : ∀ k, x ≤ v k)
    (hn : 0 ≤ s) (he : (2+s)^4 ≤ ∏ k, x*(1+v k)) :
    0.52 + alpha x * (log (2+s)-log 3) ≤ ∑ k, (phi (v k) - x*J (v k) + log x) := by
  have hx : 0 < x := by linarith
  have hh (k) := hx.trans_le (hv k)
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_prod (fun k _ => mul_ne_zero hx.ne' (add_pos zero_lt_one (hh k)).ne'),
    Real.log_pow] at h
  have hm := Finset.sum_le_sum (s:=Finset.univ) fun i _ => root_gain hl hu (hv i)
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hm
  norm_num only [Nat.cast_ofNat] at h hm
  linarith only [hm,mul_le_mul_of_nonneg_left h ((by norm_num : (0:ℝ) ≤ 2).trans
    (alpha_bounds hl hu).1)]

end Route
end Lieb
