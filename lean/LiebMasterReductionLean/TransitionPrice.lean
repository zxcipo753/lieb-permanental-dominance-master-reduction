module

public import LiebMasterReductionLean.TransitionPanel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s a c f o p w m z σ : ℝ}

theorem price_fourth (hp : 0 ≤ p) (hs : p ≤ s) (ht : s ≤ 1)
    (hσ : 0 ≤ σ) (hc : 1 ≤ σ^3*(1+2*p^2)^2) :
    PairScale.phi s ^ 2 ≤ σ*s^4 := by
  have hh : 1 ≤ σ*((1+2*s^2)^(1/3:ℝ))^2 := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
    rw [one_pow,mul_pow,← pow_mul,show 2*3 = (3*2:ℕ) by decide,pow_mul,
      PairScale.root_cube (by positivity)]
    refine hc.trans ?_
    gcongr
  rw [PairScale.phi,min_eq_left ht,div_pow,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ s^4 by positivity)]

theorem price (hp : 0 ≤ p) (hs : p ≤ s) (ht : s ≤ 1) (hσ : 0 ≤ σ)
    (hc : 1 ≤ σ^3*(1+2*p^2)^2) (hz : 0 < z) (hm : log z ≤ m)
    (ho : (m-1+1/z)/2 ≤ o) (hf : σ/z/2 ≤ f) :
    B s ≤ o + f*s^4 := by
  have h := log_le_sub_one_of_pos (show 0 < (1+PairScale.phi s^2)/z by positivity)
  rw [Real.log_div (by positivity) hz.ne',add_div] at h
  have hh := div_le_div_of_nonneg_right (price_fourth hp hs ht hσ hc) hz.le
  rw [mul_div_right_comm] at hh
  unfold B
  linarith only [h,hh,hm,ho,mul_le_mul_of_nonneg_right hf (show 0 ≤ s^4 by positivity)]

theorem normalizer (hl : 0 ≤ L) (ha : 0 < a) (hz : 0 < z) (hm : log z ≤ m)
    (hc : m-1+(1+2*a^2)/z ≤ c) (hw : 2*a/z ≤ w) :
    log (1+2*a*L+2*a^2) ≤ c + w*L := by
  have h := log_le_sub_one_of_pos (show 0 < (1+2*a*L+2*a^2)/z by positivity)
  rw [Real.log_div (by positivity) hz.ne',add_div,add_div,mul_div_right_comm] at h
  rw [add_div] at hc
  linarith only [h,hm,hc,mul_le_mul_of_nonneg_right hw hl]

theorem C_lower (p q l u v : ℕ) {x y t : ℝ}
    (hx : 0 < x) (he : (q:ℝ)*x = p) (hq : 0 < q)
    (hr : (v:ℝ)*t = u) (hv : 0 < v)
    (hc : u * (cf p q (0,1) 0 l).2 ≤ v * (cf p q (0,1) 0 l).1)
    (hy : y ≤ x*t) : y ≤ C x :=
  hy.trans (mul_le_mul_of_nonneg_left (Resolvent.lower p q l hx he hq hr hv hc) hx.le)

theorem I_upper (p q l u v : ℕ) {x t y : ℝ}
    (hx : 0 < x) (he : (q:ℝ)*x = p) (hq : 0 < q)
    (hr : (v:ℝ)*t = u) (hv : 0 < v)
    (hc : v * (cf p q (1,1) 0 l).1 ≤ u * (cf p q (1,1) 0 l).2)
    (hy : y ≤ 2*(1-t)) : y ≤ 2*(1-I x) := by
  linarith only [hy,Resolvent.upper p q l hx he hq hr hv hc]

end Transition
end Lieb
