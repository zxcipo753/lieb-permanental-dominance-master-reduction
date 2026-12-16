module

public import LiebMasterReductionLean.RootGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Panels

def lower (x : ℝ) := 2*(x-1)/(x+1)+(x-1)^3/(6*x*(x+1))

theorem lower_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => log x - lower x) (-((x-1)^4)/(6*x^2*(x+1)^2)) x := by
  have h := hasDerivAt_id' x
  have h₁ := ((h.sub_const 1).const_mul 2).div (h.add_const 1)
    (by change x+1 ≠ 0; positivity)
  have h₂ := ((h.sub_const 1).pow 3).div ((h.const_mul 6).mul (h.add_const 1))
    (by change 6*x*(x+1) ≠ 0; positivity)
  convert (Real.hasDerivAt_log hx.ne').sub (h₁.add h₂) using 1
  · rfl
  · norm_num
    field_simp
    ring

theorem lower_log {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : lower x ≤ log x := by
  have hm : AntitoneOn (fun x => log x - lower x) (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (lower_deriv (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (lower_deriv (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(lower_deriv (hx.trans_le (interior_subset ht).1)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have he := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  norm_num [lower] at he
  unfold lower
  linarith

theorem log_four : 1.38629 ≤ log 4 ∧ log 4 ≤ 1.38630 := by
  constructor
  · rw [← neg_neg (log 4),← Real.log_inv]
    apply log_cut (42396719/1000000000) <;> norm_num [Finset.sum_range_succ]
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.38630) 12)
  norm_num [Finset.sum_range_succ,Nat.factorial]

def beta (x : ℝ) := 0.06859375 + 1.2*x*jSlope 3
def gain (x s : ℝ) := 4*(log 4 - 0.578 + 0.03328125 - 1.2*x*J 3 +
  beta x * log x + (1-beta x)*log ((x+1.2*(1+s))/4))
def bound (x s : ℝ) := 4*(1.38629 - 0.578 + 0.03328125 - 1.2*x*0.538 +
  (0.06859375 + 1.2*x*0.28281) * lower x +
  (1-(0.06859375 + 1.2*x*0.28279))*lower ((x+1.2*(1+s))/4))

theorem slope_bounds : 0.28279 ≤ jSlope 3 ∧ jSlope 3 ≤ 0.28281 ∧ J 3 ≤ 0.538 := by
  unfold jSlope J
  rw [show (1:ℝ)+3 = 4 by norm_num]
  refine ⟨?_,?_,?_⟩ <;> linarith only [log_four.1,log_four.2]

theorem beta_range {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ beta x ∧ beta x ≤ 0.408 := by
  unfold beta
  have hs := jSlope_nonneg (by norm_num : (0:ℝ)<3)
  exact ⟨by positivity, by linarith only [mul_le_mul hu slope_bounds.2.1 hs zero_le_one]⟩

theorem bound_le {x s : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hs : 0 ≤ s) (ht : s ≤ 1.2) :
    bound x s ≤ gain x s := by
  have hx' := Real.log_nonpos hx.le hu
  have hv : 0 < (x+1.2*(1+s))/4 := by positivity
  have hl : (x+1.2*(1+s))/4 ≤ 1 := by linarith
  have hy := Real.log_nonpos hv.le hl
  have h₁ : beta x ≤ 0.06859375+1.2*x*0.28281 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left slope_bounds.2.1 (by positivity))
  have h₂ : 1-beta x ≤ 1-(0.06859375+1.2*x*0.28279) :=
    sub_le_sub_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left slope_bounds.1 (by positivity))) _
  obtain ⟨ha,hb⟩ := beta_range hx hu
  have h₃ := (mul_le_mul_of_nonneg_left (lower_log hx hu) (ha.trans h₁)).trans
    (mul_le_mul_of_nonpos_right h₁ hx')
  have h₄ := (mul_le_mul_of_nonneg_left (lower_log hv hl)
    ((show 0 ≤ 1-beta x by linarith).trans h₂)).trans (mul_le_mul_of_nonpos_right h₂ hy)
  unfold bound gain
  linarith only [h₃,h₄,log_four.1,mul_le_mul_of_nonneg_left slope_bounds.2.2 hx.le]

end Discount
end Lieb
