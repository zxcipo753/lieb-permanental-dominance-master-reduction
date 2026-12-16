module

public import LiebMasterReductionLean.Gain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels
open Real Balance

def J (x : ℝ) := (x-log (1+x))/x
def jSlope (x : ℝ) := ((1+x)*log (1+x)-x)/x^2

theorem cost_eq {x : ℝ} (hx : 0 ≤ x) : cost x = coefficient x * J x := by
  rcases hx.eq_or_lt with he|he
  · subst x
    norm_num [cost,J,coefficient]
  unfold cost coefficient J
  have hn := radius_nonneg hx
  field_simp

theorem J_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt J (jSlope x / (1+x)) x := by
  have h := hasDerivAt_id' x
  convert (h.sub ((h.const_add 1).log (by change 1+x ≠ 0; positivity))).div h hx.ne' using 1
  · rfl
  · unfold jSlope
    norm_num
    field_simp
    ring

theorem log_rational {x : ℝ} (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  refine compare_origin (fun t => 2*t/(2+t)) (fun t => log (1+t))
    (fun t => 4/(2+t)^2) (fun t => 1/(1+t)) ?_ ?_ (by norm_num) ?_ hx
  · intro t ht
    have h := hasDerivAt_id' t
    convert (h.const_mul 2).div (h.const_add 2) (by change 2+t ≠ 0; positivity) using 1
    ring
  · exact fun t ht => ((hasDerivAt_id' t).const_add 1).log (by change 1+t ≠ 0; positivity)
  · intro t ht
    field_simp
    linarith only [sq_nonneg t]

theorem jSlope_le {x : ℝ} (hx : 0 < x) : jSlope x ≤ 1/2 := by
  have h := log_gap hx.le
  rw [radius] at h
  field_simp at h
  unfold jSlope
  field_simp
  linarith only [h]

theorem jSlope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt jSlope ((2*x-(2+x)*log (1+x))/x^3) x := by
  have h := hasDerivAt_id' x
  have hu := h.const_add 1
  convert ((hu.mul (hu.log (by change 1+x ≠ 0; positivity))).sub h).div
    (h.pow 2) (pow_ne_zero _ hx.ne') using 1
  · rfl
  · norm_num
    field_simp
    ring

theorem jSlope_anti : AntitoneOn jSlope (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht => (jSlope_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht => (jSlope_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have hx : 0 < t := interior_subset ht
  rw [(jSlope_deriv hx).deriv]
  have he := (div_le_iff₀ (by positivity : 0 < 2+t)).mp (log_rational hx.le)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) (by positivity)

theorem phiSlope_lower {x : ℝ} (hx : 0 ≤ x) : x/(1+x) ≤ phiSlope x := by
  have hd : density x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold beta; positivity))
  unfold phiSlope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg x)]

theorem phiSlope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phiSlope (1-(1+x/(1+x)^3)*density x) x := by
  have h := hasDerivAt_id' x
  have hu := h.const_add 1
  have he := ((hasDerivAt_const x (1:ℝ)).div (h.mul hu)
    (by change x*(1+x) ≠ 0; positivity)).neg.exp
  convert h.sub (((h.pow 2).div hu (by change 1+x ≠ 0; positivity)).mul he) using 1
  · rfl
  · unfold density beta
    norm_num
    field_simp
    ring

theorem phiSlope_mono : MonotoneOn phiSlope (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun t ht => (phiSlope_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht => (phiSlope_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have hx : 0 < t := interior_subset ht
  rw [(phiSlope_deriv hx).deriv, sub_nonneg,density,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),one_mul]
  apply le_trans _ (Real.add_one_le_exp (beta t))
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  unfold beta
  field_simp
  linarith

theorem phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  refine compare_origin (fun _ => 0) phi (fun _ => 0) (fun t => phiSlope t/(1+t))
    (fun t _ => hasDerivAt_const t _) (fun _ h => phi_deriv h) phi_zero.ge ?_ hx
  intro t ht
  exact div_nonneg (le_trans (by positivity) (phiSlope_lower ht.le)) (by positivity)

end Panels
end Lieb
