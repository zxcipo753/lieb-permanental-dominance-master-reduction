module

public import LiebMasterReductionLean.Panels

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels

open Real Balance

def cost (x : ℝ) := (x - log (1+x))/(1+radius x)
def floorSmall (x : ℝ) := x - log (1+x) - x^5/4
def floorLarge (x : ℝ) := log (1+x) - 578/1000 + correction (1/(1+x))

theorem lower_identity {x : ℝ} (hx : 0 ≤ x) :
    let w := 1/(1+x)
    lower w = shape w * (4*(floorLarge x - cost x) - log (1+radius x^2/2)) := by
  intro w
  have hw : 0 < w := by unfold w; positivity
  have hr := radius_nonneg hx
  have hd : 0 < 1+radius x := by positivity
  have he : shape w = w*(1+radius x) := by
    unfold shape w radius
    field_simp
    ring
  have hq : target w = w^2*(1+radius x^2/2) := by
    unfold target w radius
    field_simp
    ring
  have ht : w*(1+x) = 1 := one_div_mul_cancel (by positivity)
  have hlog : log w = -log (1+x) := by simp [w]
  rw [lower, hq, Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog, he,
    floorLarge, cost]
  change _ = w * _ * (4*(log (1+x) - _ + correction w - _) - _)
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [ht, congrArg (· * radius x) ht]

theorem large_gain {x : ℝ} (hx : 1/2 ≤ x) :
    log (1+radius x^2/2) ≤ 4*(floorLarge x - cost x) := by
  have hx0 : 0 ≤ x := by linarith
  have hw : 0 < 1/(1+x) := by positivity
  have hl := lower_nonneg hw ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [lower_identity hx0] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (shape_pos _))

def logGap (x : ℝ) := x - log (1+x) - radius x / 2

theorem log_gap {x : ℝ} (hx : 0 ≤ x) : radius x/2 ≤ x-log (1+x) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) :
      HasDerivAt logGap (t^2/(2*(1+t)^2)) t := by
    have hn : 0 < 1+t := by linarith [ht.1]
    have hu := (hasDerivAt_id' t).const_add 1
    have h := ((hasDerivAt_id' t).sub (hu.log hn.ne')).sub
      ((((hasDerivAt_id' t).pow 2).div hu hn.ne').div_const 2)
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
    positivity
  have he := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hz : logGap 0 = 0 := by norm_num [logGap,radius]
  exact sub_nonneg.mp (hz ▸ he : 0 ≤ logGap x)

theorem small_gain {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    log (1+radius x^2/2) ≤ 4*(floorSmall x - cost x) := by
  let r := radius x
  have hr : 0 ≤ r := radius_nonneg hx
  have h₁ : r ≤ 1/6 := by
    unfold r radius
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hx,hu]
  have h₂ : x^5 ≤ 9/8 * r^2 := by
    have he : x^5 = x*(1+x)^2*r^2 := by
      unfold r radius
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul hu (pow_le_pow_left₀ (by positivity : 0 ≤ 1+x)
        (by linarith : 1+x ≤ 3/2) 2) (sq_nonneg _) (by norm_num)]) (sq_nonneg _)
  have h₃ : 3/7 * r^2 ≤ r*(x-log (1+x))/(1+r) := by
    rw [le_div_iff₀ (by positivity)]
    have he : r/2 ≤ x-log (1+x) := log_gap hx
    linarith only [mul_le_mul_of_nonneg_left he hr, mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
  have h₄ : floorSmall x - cost x = r*(x-log (1+x))/(1+r)-x^5/4 := by
    unfold floorSmall cost
    change _ - _/(1+r) = _
    field_simp
    ring
  have h₅ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r^2/2)
  rw [h₄]
  change log (1+r^2/2) ≤ _
  linarith only [h₂,h₃,h₅,sq_nonneg r]

end Panels
end Lieb
