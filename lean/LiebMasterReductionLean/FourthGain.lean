module
public import LiebMasterReductionLean.FourthQuadratic

@[expose] public section
noncomputable section
open Real Lieb.Balance Lieb.Panels Lieb.Fixed
namespace Lieb.Reduction.Fourth

def load (x : ℝ) := radius x * coefficient x ^ 2
def gain (x : ℝ) := phi x - cost x
def surplus (x d : ℝ) := 2.88 * gain x + 2*log d + 1 - d^2

theorem rad_mono {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) : radius x ≤ radius y := by
  have hy := hx.trans he
  unfold radius
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ x+y+x*y by positivity)]

theorem load_mono {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) : load x ≤ load y :=
  mul_le_mul (rad_mono hx he)
    (pow_le_pow_left₀ (coefficient_nonneg hx) (coefficient_mono hx he) _) (sq_nonneg _)
    (radius_nonneg (hx.trans he))

theorem gain_mono {x y : ℝ} (hx : 0 < x) (he : x ≤ y) : gain x ≤ gain y := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt gain (phiSlope t / (1+t) -
        ((1-1/(1+t))*(1+radius t) - (t-log (1+t))*((2*t*(1+t)-t^2)/(1+t)^2)) /
          (1+radius t)^2) t := by
    have hp := hx.trans_le ht.1
    have hr := radius_nonneg hp.le
    have h := hasDerivAt_id' t
    have k := h.const_add 1
    have hn : 1+t ≠ 0 := by positivity
    have hq := ((h.pow 2).div k hn).const_add 1
    convert (phi_deriv hp.le).sub ((h.sub (k.log hn)).div hq
      (show 1+radius t ≠ 0 by positivity)) using 1
    · rfl
    norm_num
    rfl
  have hm : MonotoneOn gain (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    have hp := hx.trans_le (interior_subset ht).1
    have hr := radius_nonneg hp.le
    have hn : 0 ≤ t-log (1+t) := by linarith only [log_le_sub_one_of_pos (show 0 < 1+t by positivity)]
    have hdens : density t ≤ t/(1+radius t) := by
      have ht' := Real.add_one_le_exp (beta t)
      rw [density,Real.exp_neg]
      refine le_trans (one_div_le_one_div_of_le (by unfold beta; positivity) ht' |>.trans' (one_div _).symm.le) ?_
      unfold beta radius
      field_simp
      linarith
    have hh : t/(1+radius t) ≤ phiSlope t := by
      change _ ≤ t-radius t*density t
      linarith only [mul_le_mul_of_nonneg_left hdens hr,
        div_mul_cancel₀ t (show 1+radius t ≠ 0 by positivity)]
    have hq := mul_nonneg hn (div_nonneg
      (show 0 ≤ 2*t*(1+t)-t^2 by nlinarith) (sq_nonneg (1+t)))
    apply sub_nonneg.mpr
    refine le_trans ?_ (div_le_div_of_nonneg_right hh (by positivity))
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (sub_le_self _ hq) ?_
    field_simp
    linarith
  exact hm (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he) he

theorem gain_low {x : ℝ} (hx : 0 ≤ x) :
    3/16 * (2 * radius x ^ 2 / (2 + radius x ^ 2)) ≤ gain x := by
  unfold gain
  linarith only [BaseGain.gain hx, log_rational (sq_nonneg (radius x))]

theorem gain_high {x k : ℝ} (hx : 0 ≤ x) (hk : k ≤ log (1+x)) :
    k - 578/1000 + correction (1/(1+x)) - (x-k)/(1+radius x) ≤ gain x := by
  have hr := radius_nonneg hx
  refine sub_le_sub ((add_le_add (sub_le_sub hk le_rfl) le_rfl).trans (phi_large hx)) ?_
  exact div_le_div_of_nonneg_right (sub_le_sub_left hk _) (by positivity)

end Lieb.Reduction.Fourth
