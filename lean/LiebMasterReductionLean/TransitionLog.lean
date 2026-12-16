module

public import LiebMasterReductionLean.TransitionLow

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s k a b c e f m o p q r u v w l h g x : ℝ}
theorem log_chord (hp : 0 < l) (hl : l ≤ x) (hh : x ≤ h)
    (ha : m+b*l ≤ log l) (hb : m+b*h ≤ log h) : m+b*x ≤ log x := by
  rcases (hl.trans hh).eq_or_lt with t|t
  · rwa [le_antisymm (hh.trans_eq t.symm) hl]
  have hx := hp.trans_le hl
  have hu := hx.trans_le hh
  have h₁ := log_le_sub_one_of_pos (div_pos hp hx)
  have h₂ := log_le_sub_one_of_pos (div_pos hu hx)
  rw [Real.log_div hp.ne' hx.ne',div_eq_mul_inv] at h₁
  rw [Real.log_div hu.ne' hx.ne',div_eq_mul_inv] at h₂
  apply le_of_mul_le_mul_left _ (mul_pos hx (sub_pos.mpr t))
  have h₃ := mul_le_mul_of_nonneg_left (by linarith only [ha,h₁] :
    m+b*l-log x ≤ l*x⁻¹-1) (sub_nonneg.mpr hh)
  have h₄ := mul_le_mul_of_nonneg_left (by linarith only [hb,h₂] :
    m+b*h-log x ≤ h*x⁻¹-1) (sub_nonneg.mpr hl)
  rw [mul_sub,mul_sub _ _ (1:ℝ),← mul_assoc _ l] at h₃
  rw [mul_sub,mul_sub _ _ (1:ℝ),← mul_assoc _ h] at h₄
  have he : x * ((h-x)*l*x⁻¹ + (x-l)*h*x⁻¹) = (h-l)*x := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hx.le,he]

def der (a : ℝ) := a+0.42*a^2
def intercept (a : ℝ) := -(a^2/2+0.28*a^3)

theorem correction_line (ha : 0 ≤ a) (hx : 0 ≤ x) (hu : x ≤ 0.5) :
    intercept a + der a*x ≤ correction x := by
  have h : 0 ≤ 1/6-x^2/10-0.14 := by nlinarith
  unfold intercept der correction
  linarith only [mul_nonneg h (pow_nonneg hx 3),sq_nonneg (x-a),
    mul_nonneg (sq_nonneg (x-a)) (add_nonneg hx (by positivity : 0 ≤ 2*a))]

theorem ratio_line (hp : 0 ≤ l) (hl : l ≤ L) (hx : 0 < x) (hh : x ≤ h) (hg : 0 < g) :
    l*(2/g-x/g^2)+(L-l)/h ≤ L/x := by
  have h₁ := div_le_div_of_nonneg_left (sub_nonneg.mpr hl) hx hh
  have h₂ : 2/g-x/g^2 ≤ 1/x := by
    field_simp
    nlinarith [sq_nonneg (x-g)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp
  rw [← mul_div_assoc,mul_one] at h₃
  rw [sub_div,sub_div] at h₁
  rw [sub_div]
  linarith only [h₁,h₃]

end Transition
end Lieb
