module

public import LiebMasterReductionLean.CubicPanels

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cubic
open Real Balance Panels

def logGap (x : ℝ) := x - log (1+x) - (radius x / 2 + x^3/(6*(1+x)^2))

theorem log_gap {x : ℝ} (hx : 0 ≤ x) : radius x/2 + x^3/(6*(1+x)^2) ≤ x-log (1+x) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) :
      HasDerivAt logGap (t^3/(3*(1+t)^3)) t := by
    have hn : 0 < 1+t := by linarith [ht.1]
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
  have hm : MonotoneOn logGap (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    have h₀ : 0 ≤ t := (interior_subset ht).1
    positivity
  have he := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hz : logGap 0 = 0 := by norm_num [logGap,radius]
  exact sub_nonneg.mp (hz ▸ he : 0 ≤ logGap x)


theorem small_gain {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    log (1+radius x^2) ≤ 6*(floorSmall x - cost x) := by
  let r := radius x
  have hr : 0 ≤ r := radius_nonneg hx
  have h₁ : r ≤ 1/6 := by
    unfold r radius
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hx,hu]
  have h₂ : x^5 ≤ 9/4 * x * r^2 := by
    have he : x^5 = (1+x)^2*x*r^2 := by
      unfold r radius
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 3/2) 2]) hx) (sq_nonneg _)
  have h₃ : (3/7 + 2/21*x) * r^2 ≤ r*(x-log (1+x))/(1+r) := by
    rw [le_div_iff₀ (by positivity)]
    have hs : r*x/9 ≤ x^3/(6*(1+x)^2) := by
      unfold r radius
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx 3)]
    have he : r/2 + r*x/9 ≤ x-log (1+x) := (add_le_add le_rfl hs).trans (log_gap hx)
    linarith only [mul_le_mul_of_nonneg_left he hr,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (3/7 + 2/21*x) * r^2)]
  have h₄ : floorSmall x - cost x = r*(x-log (1+x))/(1+r)-x^5/4 := by
    unfold floorSmall cost
    change _ - _/(1+r) = _
    field_simp
    ring
  have h₅ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r^2)
  rw [h₄]
  change log (1+r^2) ≤ _
  linarith only [h₂,h₃,h₅,sq_nonneg r,mul_le_mul_of_nonneg_right hu (sq_nonneg r)]

theorem gain {x : ℝ} (hx : 0 ≤ x) :
    log (1+radius x^2) ≤ 6*(phi x - cost x) := by
  rcases le_total x (1/2) with h|h
  · linarith only [small_gain hx h,phi_small hx]
  · linarith only [large_gain h,phi_large hx]

end Cubic
end Lieb
