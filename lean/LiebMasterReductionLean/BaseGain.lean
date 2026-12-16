module

public import LiebMasterReductionLean.BasePanels
public import LiebMasterReductionLean.CubicGain

/-!
# A gain estimate for bases of relative size at most 3/16
-/

@[expose] public section
noncomputable section
open Real
namespace Lieb.BaseGain
open Balance Panels

theorem log_gap {x : ℝ} (hx : 0 ≤ x) :
    x^4/(12*(1+x)^3) ≤ Cubic.logGap x := by
  refine compare_origin (fun t => t^4/(12*(1+t)^3)) Cubic.logGap (fun t => t^3*(4+t)/(12*(1+t)^4))
    (fun t => t^3/(3*(1+t)^3)) ?_ ?_ ?_ ?_ hx
  · intro t ht
    have hu := (hasDerivAt_id' t).const_add 1
    convert ((hasDerivAt_id' t).pow 4).div ((hu.pow 3).const_mul 12)
      (show 12*(1+t)^3 ≠ 0 by positivity) using 1
    norm_num
    field_simp
    ring
  · intro t ht
    have hn : 0 < 1+t := by positivity
    have hu := (hasDerivAt_id' t).const_add 1
    have hx3 := ((hasDerivAt_id' t).pow 3).div ((hu.pow 2).const_mul 6)
      (show 6*(1+t)^2 ≠ 0 by positivity)
    have h := ((hasDerivAt_id' t).sub (hu.log hn.ne')).sub
      (((((hasDerivAt_id' t).pow 2).div hu hn.ne').div_const 2).add hx3)
    convert h using 1
    · rfl
    · norm_num
      field_simp
      ring
  · norm_num [Cubic.logGap,radius]
  · intro t ht
    field_simp
    linarith

theorem small_gain {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 51/100) :
    3*log (1+radius x^2) ≤ 16*(floorSmall x - cost x) := by
  let r := radius x
  have hr : 0 ≤ r := radius_nonneg hx
  have h₁ : r ≤ 173/1000 := by
    unfold r radius
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hx,hu]
  have he : x^5 = (1+x)^2*x*r^2 := by
    unfold r radius
    field_simp
  have h₂ : x^5 ≤ 2281/1000 * x * r^2 := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 151/100) 2]) hx) (sq_nonneg _)
  have h₃ : (426/1000 + 94/1000*x + 31/1000*x^2) * r^2 ≤ r*(x-log (1+x))/(1+r) := by
    rw [le_div_iff₀ (by positivity)]
    have h₅ : 1103/10000*r*x ≤ x^3/(6*(1+x)^2) := by
      unfold r radius
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx 3),pow_nonneg hx 3]
    have h₆ : 365/10000*r*x^2 ≤ x^4/(12*(1+x)^3) := by
      unfold r radius
      field_simp
      linarith only [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 151/100) 2)
        (pow_nonneg hx 4),pow_nonneg hx 4]
    have h₇ : r/2 + 1103/10000*r*x + 365/10000*r*x^2 ≤ x-log (1+x) := by
      have hg := log_gap hx
      unfold Cubic.logGap at hg
      change _ ≤ x - _ - (r/2 + _) at hg
      linarith only [hg,h₅,h₆]
    linarith only [mul_le_mul_of_nonneg_left h₇ hr,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (426/1000 + 94/1000*x + 31/1000*x^2) * r^2),
      sq_nonneg r,mul_nonneg hx (sq_nonneg r),mul_nonneg (sq_nonneg x) (sq_nonneg r)]
  have h₄ : floorSmall x - cost x = r*(x-log (1+x))/(1+r)-x^5/4 := by
    unfold floorSmall cost
    change _ - _/(1+r) = _
    field_simp
    ring
  have h₅ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r^2)
  rw [h₄]
  change 3*log (1+r^2) ≤ _
  linarith only [h₂,h₃,h₅,sq_nonneg r,mul_le_mul_of_nonneg_right hu (sq_nonneg r),
    mul_nonneg (sq_nonneg (x-51/100)) (sq_nonneg r)]

theorem gain {x : ℝ} (hx : 0 ≤ x) :
    3*log (1+radius x^2) ≤ 16*(phi x - cost x) := by
  rcases le_total x (51/100) with h|h
  · linarith only [small_gain hx h,phi_small hx]
  · linarith only [large_gain h,phi_large hx]

end Lieb.BaseGain
