module

public import LiebMasterReductionLean.LogTangent

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Real Panels

def rootError (x : ℝ) := x*log x - (x-1) - (x-1)^2/2

theorem root_log {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x-1 + (1-x)^2/2 ≤ x*log x := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc x 1) :
      HasDerivAt rootError (log t -(t-1)) t := by
    have hp := hx.trans_le ht.1
    have h := hasDerivAt_id' t
    have hh := h.sub_const 1
    convert ((h.mul (Real.hasDerivAt_log hp.ne')).sub hh).sub ((hh.pow 2).div_const 2) using 1
    · rfl
    · norm_num
      field_simp
      ring
  have hm : AntitoneOn rootError (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    exact sub_nonpos.mpr (log_le_sub_one_of_pos (hx.trans_le (interior_subset ht).1))
  have hh := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  norm_num [rootError] at hh
  linarith

theorem log_three : 1.0985 ≤ log 3 ∧ log 3 ≤ 1.0987 := by
  constructor
  · rw [← neg_neg (log 3), ← Real.log_inv]
    apply log_cut (33748990/1000000000) <;> norm_num [Finset.sum_range_succ]
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.0987) 9)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem slope_bounds : 0.3238 ≤ jSlope 2 ∧ jSlope 2 ≤ 0.3241 ∧
    0.4506 ≤ J 2 ∧ J 2 ≤ 0.45075 := by
  unfold jSlope J
  rw [show (1:ℝ)+2 = 3 by norm_num]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [log_three.1,log_three.2]

def alpha (x : ℝ) := 4*(1-113/900-x*jSlope 2)

theorem alpha_bounds {x : ℝ} (hl : 0.7825 ≤ x) (hu : x ≤ 1) :
    2 ≤ alpha x ∧ alpha x ≤ 2.49 := by
  have hh := slope_bounds
  unfold alpha
  constructor <;> linarith only [mul_le_mul hl hh.1 (by norm_num) (by linarith : 0 ≤ x),
    mul_le_mul hu hh.2.1 (jSlope_nonneg (by norm_num)) zero_le_one]

theorem intercept {x : ℝ} (hl : 0.7825 ≤ x) (hu : x ≤ 1) :
    -J 2 ≤ (113/900 + x*jSlope 2)*log x - x*J 2 := by
  have hx : 0 < x := by linarith
  have h₁ : x-1 - 1.28*(1-x)^2 ≤ log x := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    refine le_trans ?_ (show 1-x⁻¹ ≤ log x by linarith)
    apply le_of_mul_le_mul_left _ hx
    rw [mul_sub x 1,mul_inv_cancel₀ hx.ne']
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (1-x)),sq_nonneg (1-x)]
  obtain ⟨ha,hb,hc,_⟩ := slope_bounds
  have ht := mul_le_mul_of_nonneg_left (root_log hx hu) (jSlope_nonneg (by norm_num : (0:ℝ) < 2))
  linarith only [h₁,ht,mul_le_mul_of_nonneg_right ha (sq_nonneg (1-x)),
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu),sq_nonneg (1-x),hu]

end Route
end Lieb
