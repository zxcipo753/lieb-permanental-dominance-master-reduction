module

public import LiebMasterReductionLean.RadialLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {s x a b : ℝ}

def majorant (x : ℝ) := 0.2989+1.22*x+0.57*x^2

theorem majorant_cube (hx : 0 ≤ x) (hu : x ≤ 0.14) :
    (0.86+x)^12 ≤ majorant x ^ 3 * (1+2*(0.86+x)^2)^2 := by
  apply sub_nonneg.mp
  have h : majorant x ^ 3 * (1+2*(0.86+x)^2)^2 - (0.86+x)^12 =
      449441723218362521/976562500000000000000+42155387773162497/19531250000000000000*x +
        x*(0.14-x)*(500315304656691081/390625000000000000*x^0 +
        11023881654314041/781250000000000*x^1 +
        1024030248093451/15625000000000*x^2 +
        134277529978571/781250000000*x^3 +
        180371138523/625000000*x^4 +
        5132391325037/15625000000*x^5 +
        80803534327/312500000*x^6 +
        1744534253/12500000*x^7 +
        12384307/250000*x^8 +
        523/50*x^9 +
        1*x^10) := by
    unfold majorant
    ring
  rw [h]
  have := sub_nonneg.mpr hu
  positivity

theorem majorant_exp (hx : 0 ≤ x) :
    1+majorant x ≤ exp (2*(0.1308+0.47*x)) := by
  have h : (1.2989:ℝ) ≤ exp 0.2616 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2616) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : 1+0.94*x+(0.94*x)^2/2 ≤ exp (0.94*x) := by
    simpa [Finset.sum_range_succ,Nat.factorial] using Real.sum_le_exp_of_nonneg
      (show 0 ≤ 0.94*x by positivity) 3
  rw [show 2*(0.1308+0.47*x) = 0.2616+0.94*x by ring,exp_add]
  refine le_trans ?_ (mul_le_mul h he (by positivity) (exp_pos _).le)
  unfold majorant
  linarith only [hx,sq_nonneg x]

theorem B_initial (hs : 0.86 ≤ s) (ht : s ≤ 1) :
    PairScale.B s ≤ 0.1308+0.47*(s-0.86) := by
  have hx : 0 ≤ s-0.86 := by linarith
  have hp : 0 ≤ majorant (s-0.86) := by unfold majorant; positivity
  have he : PairScale.phi s ^ 2 ≤ majorant (s-0.86) := by
    have hh := majorant_cube hx (by linarith)
    rw [add_sub_cancel] at hh
    rw [PairScale.phi,min_eq_left ht]
    apply (pow_le_pow_iff_left₀ (by positivity) hp (by decide : 3 ≠ (0:ℕ))).mp
    rw [div_pow,div_pow,← pow_mul,← pow_mul,show 2*3 = (3*2:ℕ) by decide,
      pow_mul,pow_mul,PairScale.root_cube (by positivity),div_le_iff₀ (by positivity)]
    convert hh using 1
    ring
  rw [PairScale.B,div_le_iff₀ (by norm_num),mul_comm,log_le_iff_le_exp (by positivity)]
  exact (add_le_add le_rfl he).trans (majorant_exp hx)

theorem phi_sq (hs : 1 ≤ s) : PairScale.phi s ^ 2 ≤ 0.481*s^2 := by
  have hh : 1 ≤ (0.481:ℝ) * ((1+2*(1:ℝ)^2)^(1/3:ℝ))^2 := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
    rw [mul_pow,← pow_mul,show 2*3 = (3*2:ℕ) by decide,pow_mul,PairScale.root_cube (by positivity)]
    norm_num
  rw [PairScale.phi,min_eq_right hs,mul_one,div_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s)]

theorem B_linear {z m c e : ℝ} (hs : 1 ≤ s) (ha : a ≤ s) (hb : s ≤ b)
    (hz : 0 < z) (hm : log z ≤ m)
    (hc : (m - 1 + (1-0.481*a*b)/z)/2 ≤ c)
    (he : 0.481*(a+b)/z/2 ≤ e) : PairScale.B s ≤ c + e*s := by
  have h := log_le_sub_one_of_pos (show 0 < (1+PairScale.phi s^2)/z by positivity)
  rw [Real.log_div (by positivity) hz.ne'] at h
  have hq : 1+PairScale.phi s^2 ≤ 1-0.481*a*b + 0.481*(a+b)*s := by
    linarith only [phi_sq hs,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have ht := div_le_div_of_nonneg_right hq hz.le
  rw [add_div (1-0.481*a*b),mul_div_right_comm] at ht
  unfold PairScale.B
  linarith only [h,ht,hc,mul_le_mul_of_nonneg_right he (zero_le_one.trans hs),hm]

end Radial
end Lieb
