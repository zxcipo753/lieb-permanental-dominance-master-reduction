module

public import LiebMasterReductionLean.QuadraticLaplace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Filter
variable {a b t : ℝ}

def flow (a t : ℝ) := exp (-(1+a)*t)
def delta (a b t : ℝ) := exp (-t)/t*(exp (-a*t)-exp (-b*t))

theorem flow_int (ha : 0 ≤ a) : IntegrableOn (flow a) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by linarith : -(1+a) < 0) _

theorem flow_mean (ha : 0 ≤ a) : (∫ t in Ioi 0, flow a t) = 1/(1+a) := by
  unfold flow
  rw [integral_exp_mul_Ioi (by linarith : -(1+a) < 0)]
  rw [mul_zero,exp_zero,neg_div_neg_eq]

theorem flow_deriv (x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => -flow y t / t) (flow x t) x := by
  have h := (((((hasDerivAt_id' x).const_add 1).neg.mul_const t).exp).neg.div_const t)
  convert h using 1
  · rfl
  unfold flow
  simp only [Pi.neg_apply]
  field_simp

theorem flow_segment (hab : a ≤ b) (ht : 0 < t) :
    (∫ x in Ioc a b, flow x t) = delta a b t := by
  rw [← intervalIntegral.integral_of_le hab]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => flow_deriv x ht) (Continuous.intervalIntegrable (by unfold flow; fun_prop) _ _)).trans ?_
  unfold flow delta
  simp_rw [show ∀ x, -(1+x)*t = -t+-x*t by intro; ring,exp_add]
  ring

theorem flow_reciprocal (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc a b, 1/(1+x)) = log (1+b)-log (1+a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hp (x : ℝ) (hx : x ∈ uIcc a b) : 0 < 1+x := by
    rw [uIcc_of_le hab] at hx
    linarith [hx.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => log (1+x)) (fun x hx => ?_)
      (ContinuousOn.intervalIntegrable (by fun_prop (disch := intro x hx; exact (hp x hx).ne')))
  exact ((hasDerivAt_id' x).const_add 1).log (hp x hx).ne'

theorem flow_prod (ha : 0 ≤ a) (b : ℝ) :
    Integrable (Function.uncurry flow)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc a b) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  refine (hi.mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
    (Continuous.aestronglyMeasurable (by unfold Function.uncurry flow; fun_prop)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume)
    (measurableSet_Ioc.prod measurableSet_Ioi)] with z hz
  have h : 0 < z.1 := ha.trans_lt hz.1.1
  have ht : 0 < z.2 := hz.2
  simp only [Function.uncurry,flow,Real.norm_eq_abs,abs_of_pos (exp_pos _),one_mul]
  apply exp_le_exp.mpr
  nlinarith

theorem log_delta (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in Ioi 0, delta a b t) = log (1+b)-log (1+a) := by
  rw [← flow_reciprocal ha hab]
  refine (setIntegral_congr_fun measurableSet_Ioi
    (f:=delta a b) (g:=fun t => ∫ x in Ioc a b, flow x t)
    (fun t ht => (flow_segment hab ht).symm)).trans ?_
  rw [← integral_integral_swap (f:=flow) (flow_prod ha b)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => flow_mean (ha.trans hx.1.le)

end Laplace
end Lieb
