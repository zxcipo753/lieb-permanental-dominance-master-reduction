module

public import LiebMasterReductionLean.ResolventLog
public import LiebMasterReductionLean.ResolventFraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Resolvent
open Real Set Filter MeasureTheory Topology
variable {x y t : ℝ}

/-- The elementary logarithmic support before integration. -/
theorem weighted_log (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    log (1+x*t) + (log y-log x) * (1-1/(1+x*t)) ≤ log (1+y*t) := by
  have hp : 0 < 1+x*t := by positivity
  have hq : 0 < 1+y*t := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  have g := log_le_sub_one_of_pos (mul_pos (div_pos hy hx) (div_pos hp hq))
  rw [log_mul (by positivity) (by positivity),log_div hy.ne' hx.ne',log_div hp.ne' hq.ne'] at g
  rw [log_div hp.ne' hq.ne'] at h
  have he : (1+x*t)/(1+y*t)-1 + (x*t) * (y/x * ((1+x*t)/(1+y*t))-1) = 0 := by
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_left_comm _ (log y - log x),mul_sub, mul_one,
    mul_one_div_cancel hp.ne']
  linarith only [h,mul_le_mul_of_nonneg_left g (mul_pos hx ht).le,he]

theorem C_support (hx : 0 < x) (hy : 0 < y) :
    C x + (log y-log x) * (1-I x) ≤ C y := by
  have he := integrableOn_exp_neg_Ioi 0
  have hd : IntegrableOn (fun t => exp (-t) - exp (-t)/(1+x*t)) (Ioi 0) :=
    he.sub (I_int hx)
  have hi := hd.const_mul (log y-log x)
  have h := integral_mono_ae ((log_int hx).add hi) (log_int hy) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    simpa only [add_mul, mul_assoc,sub_mul,one_mul,one_div,inv_mul_eq_div,
      Pi.add_apply,logdensity] using
      mul_le_mul_of_nonneg_right (weighted_log hx hy ht) (exp_pos (-t)).le)
  simp only [Pi.add_apply] at h
  rw [integral_add (log_int hx) hi,C_def hx,C_def hy,integral_const_mul,
    integral_sub he (I_int hx), integral_exp_neg_Ioi_zero,← I_def] at h
  exact h

theorem C_tangent (hx : 0 < x) (hy : 0 < y) :
    C y ≤ C x + ((y-x)/x) * (1-I x) := by
  have he := integrableOn_exp_neg_Ioi 0
  have hd : IntegrableOn (fun t => exp (-t) - exp (-t)/(1+x*t)) (Ioi 0) :=
    he.sub (I_int hx)
  have hi := hd.const_mul ((y-x)/x)
  have h := integral_mono_ae (log_int hy) ((log_int hx).add hi) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have h : 0 < t := ht
    have g := log_le_sub_one_of_pos (by positivity : 0 < (1+y*t)/(1+x*t))
    rw [log_div (by positivity) (by positivity)] at g
    simp only [Pi.add_apply,logdensity]
    have hg : (1+y*t)/(1+x*t)-1 = ((y-x)/x) * (1-1/(1+x*t)) := by
      field_simp
      ring
    rw [hg] at g
    have hu := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp g) (exp_pos (-t)).le
    simpa only [add_mul, mul_assoc,sub_mul,one_mul,one_div,inv_mul_eq_div] using hu)
  simp only [Pi.add_apply] at h
  rw [integral_add (log_int hx) hi,C_def hx,C_def hy,integral_const_mul,
    integral_sub he (I_int hx), integral_exp_neg_Ioi_zero,← I_def] at h
  exact h

theorem slope_min (hx : 0 < x) : x/(1+2*x) ≤ 1-I x := by
  have h₁ := recurrence 0 hx
  have h₂ := V_le 1 hx
  have h₃ := split 0 hx
  rw [initial] at h₃
  norm_num at h₁
  rw [div_le_iff₀ (by positivity), I]
  nlinarith only [h₃, congrArg (x * ·) h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg x),
    congrArg (x * ·) h₃]

end Resolvent
end Lieb
