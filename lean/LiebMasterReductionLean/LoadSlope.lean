module

public import LiebMasterReductionLean.LargeQuartet
public import LiebMasterReductionLean.Concavity

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

open Panels Real

def logExcess (u : ℝ) := (u^2+2*u^3/5)/(1+u^2) - log (1+u^2)

theorem logExcess_deriv (u : ℝ) :
    HasDerivAt logExcess (u^2*(6/5-2*u+2*u^2/5)/(1+u^2)^2) u := by
  have hu := hasDerivAt_id' u
  have hd := (hu.pow 2).const_add 1
  have hn : 1+u^2 ≠ 0 := by positivity
  convert (((hu.pow 2).add (((hu.pow 3).const_mul 2).div_const 5)).div hd hn).sub
    (hd.log hn) using 1
  · rfl
  · norm_num
    field_simp
    ring

theorem logExcess_nonneg {u : ℝ} (hu : 4/5 ≤ u) (hv : u ≤ 1) : 0 ≤ logExcess u := by
  have hm : AntitoneOn logExcess (Set.Icc (4/5) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (logExcess_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (logExcess_deriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp (interior_subset ht)
    rw [(logExcess_deriv t).deriv]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_)
      (sq_nonneg _)
    nlinarith
  refine le_trans ?_ (hm ⟨hu,hv⟩ ⟨by norm_num,le_rfl⟩ hv)
  norm_num [logExcess]
  linarith only [Five.log_two]

theorem small_slope {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) :
    u*jSlope (u^2) ≤ 2/5 := by
  rcases le_total u (4/5) with h|h
  · exact (mul_le_mul_of_nonneg_left (jSlope_le (by positivity)) hu.le).trans (by linarith)
  have he := logExcess_nonneg h hv
  unfold logExcess at he
  unfold jSlope
  field_simp at he ⊢
  linarith only [he]

theorem large_slope {t : ℝ} (ht : 1 ≤ t) : jSlope t ≤ 2/5 := by
  have he := jSlope_anti (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr (zero_lt_one.trans_le ht)) ht
  refine he.trans ?_
  norm_num [jSlope]
  linarith only [Five.log_two]

theorem J_identity {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) = x*(1-J x) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp
  rw [J,mul_sub,mul_div_cancel₀ _ h.ne',mul_one,sub_sub_cancel]

theorem quadratic_log {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    y*(1-J t) - jSlope t/(1+t)*(y^2-t*y) ≤ log (1+y) := by
  have h := J_le_tangent ht.le hy
  rw [rate,ite_eq_right ht.ne'] at h
  rw [J_identity hy]
  linarith only [mul_le_mul_of_nonneg_left h hy]

end Quartet
end Lieb
