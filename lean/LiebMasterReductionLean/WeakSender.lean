module

public import LiebMasterReductionLean.WeakEstimates

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
namespace Params
variable {s d w r x y z a b c t : ℝ} (h : Params s d)
include h

theorem average_sq (hc : 0 ≤ c) (hc' : c ≤ 1) (x y : ℝ) :
    (c*x+d*y)^2 ≤ (1+s+d)*(c*x^2+(1-beta s d)*d*y^2) := by
  have hs := h.pos
  have hd := h.dp
  have he : (c*x+d*y)^2 ≤ (1+(s+d)) * ((c*x)^2+(d*y)^2/(s+d)) := by
    field_simp
    linarith only [sq_nonneg ((s+d)*c*x-d*y)]
  have h₁ : (c*x)^2 ≤ c*x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg hc (sq_nonneg x))]
  have h₂ : (d*y)^2/(s+d) ≤ (1-beta s d)*d*y^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.charge_cap (by positivity : 0 ≤ d*y^2)]
  rw [add_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))

theorem tilt_mono (hx : 0 ≤ x) (_hy : 0 ≤ y) (hm : y ≤ d) (hw : w ≤ x+y) :
    w-beta s d*min d w ≤ x+(1-beta s d)*y := by
  rcases le_total w d with hl|hl
  · rw [min_eq_right hl]
    linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h.beta_le.le),
      mul_nonneg h.beta_pos.le hx]
  rw [min_eq_left hl]
  linarith only [hw,mul_le_mul_of_nonneg_left hm h.beta_pos.le]

theorem retained (hw : 0 ≤ w) (hr : 0 < r) (hd : T d w ≤ r)
    (hp : w^2/r ≤ phi s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : y ≤ d) :
    (H s d-beta s d*d)*min w (x+y)^2 ≤
      (x+(1-beta s d)*y)*phi s*r := by
  let v := min w (x+y)
  have hv : 0 ≤ v := le_min hw (by positivity)
  have hv' : v ≤ w := min_le_left _ _
  have ht : T d v ≤ r := by
    refine le_trans ?_ hd
    unfold T D
    gcongr
  have h₁ := div_le_div_of_nonneg_left (sq_nonneg v) (T_pos _ _) ht
  have h₂ := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv hv' 2) hr.le).trans hp
  have he := (h.tilted hv h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (h.tilt_mono hx hy hm (min_le_right w _)) (phi_pos h.pos).le)
  rw [← mul_div_assoc,div_le_iff₀ hr] at he
  exact he

theorem clipped (hr : 1 ≤ r) (ht : 0 < t) (ht' : t ≤ 0.1) (hz : 0 ≤ z)
    (he : a^2 ≤ (1+s+d)*z) :
    3/2*(H s d-beta s d*d)*a^2 ≤ (2/t*z)*phi s*r := by
  have hphi := phi_pos h.pos
  have h₁ : 20 ≤ 2/t := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left he h.budget_pos.le
  have h₃ := mul_le_mul_of_nonneg_right h.budget_cap hz
  refine le_trans (b:=20*z*phi s) (by linarith only [h₂,h₃]) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hz) hphi.le).trans
    (le_mul_of_one_le_right (by positivity) hr)

theorem together (hw : 0 ≤ w) (he : w ≤ x+y+a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hm : y ≤ d) (hr : 1 ≤ r) (hd : T d w ≤ r)
    (hp : w^2/r ≤ phi s) (ht : 0 < t) (ht' : t ≤ 0.1) (hz : 0 ≤ z)
    (hsq : a^2 ≤ (1+s+d)*z) :
    0.6*(H s d-beta s d*d)*(w^2/r) ≤
      (x+(1-beta s d)*y+(2/t*z))*phi s := by
  have h₁ := h.retained hw (by linarith : 0 < r) hd hp hx hy hm
  have h₂ := h.clipped hr ht ht' hz hsq
  have h₃ : w ≤ min w (x+y)+a := by
    rw [← min_add_add_right]
    exact le_min (by linarith) he
  have h₄ : 0.6*w^2 ≤ min w (x+y)^2+3/2*a^2 := by
    linarith only [pow_le_pow_left₀ hw h₃ 2,sq_nonneg (2*min w (x+y)-3*a)]
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < r)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ h.budget_pos.le]

end Params

end WeakAxis
end Lieb
