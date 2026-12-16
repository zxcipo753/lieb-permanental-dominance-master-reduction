module

public import LiebMasterReductionLean.PairSignals

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Panels
theorem cubic_support {w : ℝ} (hw : 0 < w) (hu : w ≤ 3/5) :
    0.03328125 + 0.06859375 * log (4*w) ≤ correction w := by
  have he := log_le_sub_one_of_pos (by positivity : 0 < 4*w)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hu 2) (pow_nonneg hw.le 3)
  unfold correction
  linarith only [he,hh,pow_nonneg hw.le 3,sq_nonneg (w-1/4),
    mul_nonneg hw.le (sq_nonneg (w-1/4))]

theorem root_gain {x v : ℝ} (hl : 0.59 ≤ x) (hv : 1.2*x ≤ v) :
    (log 4 - 0.578 + 0.03328125 - 1.2*x*J 3 + beta x * log x)
      + (1-beta x) * (log (x*(1+v)) - log 4) ≤ phi v - 1.2*x*J v + log x := by
  have hx : 0 < x := by linarith
  have hp : 0 < v := by linarith
  have hs := supportJ (by norm_num : (0:ℝ) < 3) hp
  unfold remainderJ at hs
  rw [show (1:ℝ)+3 = 4 by norm_num] at hs
  have ht := phi_large hp.le
  unfold floorLarge at ht
  have he := cubic_support (by positivity : 0 < 1/(1+v))
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [hl,hv]))
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by positivity),
    Real.log_one,zero_sub] at he
  unfold beta
  rw [Real.log_mul hx.ne' (by positivity)]
  linarith only [he,ht,mul_le_mul_of_nonneg_left hs hx.le]

theorem packet_gain {x s : ℝ} {v : Fin 4 → ℝ}
    (hl : 0.59 ≤ x) (hu : x ≤ 1) (hv : ∀ k, 1.2*x ≤ v k)
    (hn : 0 ≤ s) (he : (x+1.2*(1+s))^4 ≤ ∏ k, x*(1+v k)) :
    gain x s ≤ ∑ k, (phi (v k) - 1.2*x*J (v k) + log x) := by
  have hx : 0 < x := by linarith
  have hh (k) : 0 < v k := by linarith only [hl,hv k]
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_prod (fun k _ => mul_ne_zero hx.ne' (add_pos zero_lt_one (hh k)).ne'),
    Real.log_pow] at h
  have hm := Finset.sum_le_sum (s:=Finset.univ) fun i _ => root_gain hl (hv i)
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hm
  norm_num only [Nat.cast_ofNat] at h hm
  rw [gain,Real.log_div (by positivity) (by norm_num)]
  linarith only [hm,mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1-beta x by linarith only [(beta_range hx hu).2])]

end Discount
end Lieb
