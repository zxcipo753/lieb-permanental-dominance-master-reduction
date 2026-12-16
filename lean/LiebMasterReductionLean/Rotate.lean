module

public import LiebMasterReductionLean.AnalyticMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

theorem circle_rotation (f : ℂ → ℝ) (c : ℂ) (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    circleAverage (fun z => f (u*z)) c r = circleAverage f (u*c) r := by
  rw [circleAverage_def, circleAverage_eq_integral_add u.arg]
  have he (t : ℝ) : u * circleMap c r t = circleMap (u*c) r (t+u.arg) := by
    have hh := u.norm_mul_exp_arg_mul_I
    rw [hu,Complex.ofReal_one,one_mul] at hh
    simp only [circleMap,Complex.ofReal_add,add_mul,Complex.exp_add,hh]
    ring
  simp_rw [he]

theorem circle_unit (f : ℂ → ℝ) (z : ℂ) :
    circleAverage (fun u => f (u*z)) 0 1 = circleAverage f 0 ‖z‖ := by
  rw [circleAverage_def,circleAverage_eq_integral_add z.arg]
  have he (t : ℝ) : circleMap 0 1 t * z = circleMap 0 ‖z‖ (t+z.arg) := by
    simp only [circleMap_zero,Complex.ofReal_one,one_mul,Complex.ofReal_add,
      add_mul,Complex.exp_add]
    rw [mul_left_comm,Complex.norm_mul_exp_arg_mul_I]
  simp_rw [he]

theorem circle_swap {f : ℂ → ℝ} (hf : Continuous f) (c : ℂ) (r : ℝ) :
    CircleIntegrable (fun u => circleAverage (fun z => f (u*z)) c r) 0 1 ∧
    circleAverage (fun u => circleAverage (fun z => f (u*z)) c r) 0 1 =
    circleAverage (fun z => circleAverage (fun u => f (u*z)) 0 1) c r := by
  let F := fun s t => f (circleMap 0 1 s * circleMap c r t)
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    exact hf.comp (((continuous_circleMap _ _).comp continuous_fst).mul
      ((continuous_circleMap _ _).comp continuous_snd))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact IntegrableOn.mono_set (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)) (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hp : 0 ≤ 2*π := by positivity
  constructor
  · unfold CircleIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp]
    simp only [circleAverage_def,intervalIntegral.integral_of_le hp,smul_eq_mul]
    exact hi.integral_prod_left.const_mul _
  simp only [circleAverage_def,intervalIntegral.integral_of_le hp,smul_eq_mul,
    integral_const_mul]
  rw [integral_integral_swap (f := F) hi]

theorem LogMean.radial {f : ℂ → ℝ} (hf : LogMean f) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage f 0 ‖c‖ ≤ circleAverage (fun z => circleAverage f 0 ‖z‖) c r := by
  obtain ⟨hi,he⟩ := circle_swap hf.cont c r
  simp_rw [circle_unit] at he
  rw [← he, ← circle_unit]
  refine circleAverage_mono (hf.cont.comp (continuous_id.mul continuous_const)
    |>.continuousOn.circleIntegrable') hi (fun u hu => ?_)
  have hn : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  rw [circle_rotation _ _ _ hn]
  exact hf.submean _ hr

end Tilt
end Lieb
