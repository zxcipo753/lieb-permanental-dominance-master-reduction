module

public import LiebMasterReductionLean.PairSignal
public import LiebMasterReductionLean.PairLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {x t y s : ℝ}

def cubicLog (x : ℝ) := 2*((x-1)/(x+1)) + (2/3)*((x-1)/(x+1))^3

theorem cubic_deriv (hx : 0 < x) :
    HasDerivAt (fun u => log u - cubicLog u) ((x-1)^4/(x*(x+1)^4)) x := by
  have h := hasDerivAt_id' x
  have hh := (h.sub_const 1).div (h.add_const 1) (by change x+1 ≠ 0; positivity)
  convert (Real.hasDerivAt_log hx.ne').sub
    ((hh.const_mul 2).add ((hh.pow 3).const_mul (2/3))) using 1
  · rfl
  norm_num
  field_simp
  ring

theorem cubic_lower (hx : 1 ≤ x) : cubicLog x ≤ log x := by
  have hp (u : ℝ) (hu : u ∈ Set.Ici (1:ℝ)) := zero_lt_one.trans_le (show 1 ≤ u from hu)
  have hm : MonotoneOn (fun u => log u - cubicLog u) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u hu => (cubic_deriv (hp u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (cubic_deriv (hp u (interior_subset hu))).differentiableAt.differentiableWithinAt)
    intro u hu
    have h := hp u (interior_subset hu)
    rw [(cubic_deriv h).deriv]
    positivity
  have hh := hm (Set.mem_Ici.mpr le_rfl) hx hx
  apply sub_nonneg.mp
  simpa [cubicLog] using hh

theorem log_lo (a : ℝ) (ha : 1 ≤ a) (he : a^32 ≤ x) (hv : y ≤ 32 * cubicLog a) :
    y ≤ log x := by
  have h := Real.log_le_log (pow_pos (zero_lt_one.trans_le ha) 32) he
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hv,cubic_lower ha]

theorem log_hi (a : ℝ) (ha : 1 ≤ a) (hx : 0 < x) (he : x ≤ a^32)
    (hv : -32 * Discount.lower a⁻¹ ≤ y) : log x ≤ y := by
  have h := Real.log_le_log hx he
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have ht := Discount.lower_log (inv_pos.mpr (zero_lt_one.trans_le ha))
    (inv_le_one_of_one_le₀ ha)
  rw [Real.log_inv] at ht
  linarith only [h,hv,ht]

theorem two_log : log 2 ≤ 0.69315 := by
  have h := Discount.log_four.2
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem charge_support {t l u b m : ℝ} (ht : 0 < t)
    (hl : l ≤ log (1+t)) (hu : log (1+t) ≤ u)
    (hb : (t-l)/t - ((1+t)*l-t)/t^2/(1+t)*t ≤ b)
    (hm : ((1+t)*u-t)/t^2/(1+t) ≤ m)
    (hx : 0 ≤ x) : J x ≤ b + m*x := by
  have h₀ := J_le_tangent ht.le hx
  have h₁ : ((1+t)*l-t)/t^2/(1+t) ≤ rate t := by
    rw [rate,ite_eq_right ht.ne',jSlope]
    gcongr
  have h₂ : rate t ≤ m := by
    rw [rate,ite_eq_right ht.ne',jSlope]
    exact (show ((1+t)*log (1+t)-t)/t^2/(1+t) ≤ ((1+t)*u-t)/t^2/(1+t) by gcongr).trans hm
  have h₃ : J t ≤ (t-l)/t := by rw [J]; gcongr
  linarith only [h₀,h₃,hb,mul_le_mul_of_nonneg_right h₁ ht.le,mul_le_mul_of_nonneg_right h₂ hx]

end Radial
end Lieb
