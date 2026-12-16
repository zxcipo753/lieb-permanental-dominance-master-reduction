module

public import LiebMasterReductionLean.WeakLogMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
open MeasureTheory Set Resolvent

def poly (g z y : ℝ) := 1+g*y+z*y^2
def integrand (g z y : ℝ) := log (poly g z y)*exp (-y)
def P (g z : ℝ) := ∫ y in Ioi 0, integrand g z y

variable {u v x y z w : ℝ}

theorem poly_one (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    1 ≤ poly u v y :=
  (le_add_of_nonneg_right (mul_nonneg hu hy)).trans
    (le_add_of_nonneg_right (mul_nonneg hv (sq_nonneg y)))

theorem poly_int (hu : 0 ≤ u) (hv : 0 ≤ v) : IntegrableOn (integrand u v) (Ioi 0) := by
  let r := 1+u+v
  have hr : 0 < r := by unfold r; positivity
  refine ((log_int hr).const_mul 2).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold integrand
    refine ContinuousOn.mul (ContinuousOn.log ?_ ?_) (by fun_prop)
    · unfold poly; fun_prop
    intro t ht
    exact (zero_lt_one.trans_le (poly_one hu hv (le_of_lt ht))).ne'
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have h := poly_one hu hv hy'.le
  have hs : poly u v y ≤ (1+r*y)^2 := by
    have hh : v ≤ r^2 := by unfold r; nlinarith
    unfold poly
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg y),
      mul_le_mul_of_nonneg_right (show u ≤ 2*r by unfold r; linarith) hy'.le]
  have he := log_le_log (zero_lt_one.trans_le h) hs
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [integrand,Real.norm_of_nonneg (mul_nonneg (log_nonneg h) (exp_pos _).le),
    logdensity,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (exp_pos _).le

theorem P_mono (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u ≤ w) (hz : v ≤ z) : P u v ≤ P w z := by
  refine integral_mono_ae (poly_int hu hv) (poly_int (hu.trans hw) (hv.trans hz)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hh : 0 < y := hy
  exact mul_le_mul_of_nonneg_right
    (log_le_log (zero_lt_one.trans_le (poly_one hu hv hh.le)) (by unfold poly; gcongr)) (exp_pos _).le

theorem P_roots (hx : 0 < x) (hy : 0 < y) : P (x+y) (x*y) = C x+C y := by
  rw [P,← C_def hx,← C_def hy,← integral_add (log_int hx) (log_int hy)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hh : 0 < t := ht
  rw [integrand,poly,show 1+(x+y)*t+x*y*t^2 = (1+x*t)*(1+y*t) by ring,
    Real.log_mul (by positivity) (by positivity),add_mul]
  rfl

theorem log_mix {a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b = 1) : a*log x+b*log y ≤ log (a*x+b*y) := by
  have ht : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · have : 0 < b := by linarith
      positivity
    positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hx ht)
  have h₂ := log_le_sub_one_of_pos (div_pos hy ht)
  rw [Real.log_div hx.ne' ht.ne',div_eq_mul_inv] at h₁
  rw [Real.log_div hy.ne' ht.ne',div_eq_mul_inv] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    mul_inv_cancel₀ ht.ne',congrArg (fun q => q*log (a*x+b*y)) he,he]

theorem P_concave {a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    a*P u v + b*P w z ≤ P (a*u+b*w) (a*v+b*z) := by
  rw [P,P,P,← integral_const_mul,← integral_const_mul,
    ← integral_add ((poly_int hu hv).const_mul _) ((poly_int hw hz).const_mul _)]
  refine integral_mono_ae
    (show IntegrableOn (fun y => a*integrand u v y+b*integrand w z y) (Ioi 0) volume from
      ((poly_int hu hv).const_mul a).add ((poly_int hw hz).const_mul b))
    (poly_int (by positivity) (by positivity)) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  have hh : 0 ≤ y := le_of_lt hy
  have hl := log_mix (zero_lt_one.trans_le (poly_one hu hv hh))
    (zero_lt_one.trans_le (poly_one hw hz hh)) ha hb he
  rw [show a*poly u v y+b*poly w z y = poly (a*u+b*w) (a*v+b*z) y by
    unfold poly; linarith only [he]] at hl
  simp only [integrand,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hl (exp_pos _).le

end WeakAxis
end Lieb
