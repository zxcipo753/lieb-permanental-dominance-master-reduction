module

public import LiebMasterReductionLean.Tilt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

def kernel (z : ℝ) := exp (-z) / z
def tail (y : ℝ) := ∫ z in Ioi y, kernel z

theorem kernel_cont {z : ℝ} (hz : 0 < z) : ContinuousAt kernel z :=
  continuousAt_id.neg.rexp.div continuousAt_id hz.ne'

theorem kernel_integrable {y : ℝ} (hy : 0 < y) : IntegrableOn kernel (Ioi y) := by
  apply Integrable.mono' ((integrableOn_exp_neg_Ioi y).div_const y)
  · exact ContinuousOn.aestronglyMeasurable
      (fun z hz => (kernel_cont (hy.trans hz)).continuousWithinAt) measurableSet_Ioi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  have h : y < z := hz
  rw [kernel, Real.norm_of_nonneg (div_nonneg (exp_pos _).le (hy.trans h).le)]
  exact div_le_div_of_nonneg_left (exp_pos _).le hy h.le

theorem tail_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt tail (-kernel y) y := by
  have he : y ≤ y+1 := by linarith
  have hi : IntervalIntegrable kernel volume y (y+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr
      ((kernel_integrable hy).mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_left hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ h => kernel_cont h) y hy)
    (kernel_cont hy)
  refine (hd.add_const (tail (y+1))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hy (by linarith : y < y+1)] with t ht
  exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Ioi_sub_Ioi
    (kernel_integrable ht.1) ht.2.le))

def closedForm (x : ℝ) :=
  -log (1+x) + x * (1 - density x) + tail (beta x)

theorem closedForm_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt closedForm (phiSlope x/(1+x)) x := by
  have h := hasDerivAt_id' x
  have hb : 0 < beta x := by unfold beta; positivity
  have hd := (hasDerivAt_const x (1:ℝ)).div (h.mul (h.const_add 1))
    (by change x*(1+x) ≠ 0; positivity)
  have hu := (h.const_add 1).log (by change 1+x ≠ 0; positivity)
  convert (hu.neg.add (h.mul (hd.neg.exp.const_sub 1))).add
    ((tail_deriv hb).comp x hd) using 1
  · rfl
  · norm_num [kernel,phiSlope,density,beta]
    field_simp
    ring

theorem beta_limit : Tendsto beta (𝓝[>] 0) atTop := by
  unfold beta
  simp only [one_div]
  refine tendsto_inv_nhdsGT_zero.comp (f := fun t => t * (1+t)) ?_
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun x : ℝ => x*(1+x)) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  exact mul_pos hp (by positivity)

theorem closedForm_limit : Tendsto closedForm (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto density (𝓝[>] 0) (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp beta_limit)
  have ht : Tendsto (fun x => tail (beta x)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_Ioi_zero beta_limit
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((hx.const_add 1).log (by norm_num)).neg
  unfold closedForm
  simpa using (hl.add (hx.mul (he.const_sub 1))).add ht

theorem phi_closed {x : ℝ} (hx : 0 < x) : phi x = closedForm x := by
  let f := fun t => phi t - closedForm t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f 0 t := by
    have he := (phi_deriv ht.le).sub (closedForm_deriv ht)
    rw [sub_self] at he
    exact he
  have hc : ∀ y : ℝ, 0 < y → f y = f x := by
    intro y hy
    refine (convex_Ioi 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t h => (hd t h).differentiableAt.differentiableWithinAt) ?_ hy hx
    intro t h
    rw [fderivWithin_of_isOpen isOpen_Ioi h,(hd t h).hasFDerivAt.fderiv]
    simp
  have he : Tendsto f (𝓝[>] 0) (𝓝 (f x)) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin (fun y hy => (hc y hy).symm))
  have hl : Tendsto f (𝓝[>] 0) (𝓝 (phi 0 - 0)) :=
    ((phi_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub closedForm_limit
  have hz := tendsto_nhds_unique he hl
  rw [phi_zero,sub_zero] at hz
  exact sub_eq_zero.mp hz

end Tilt
end Lieb
