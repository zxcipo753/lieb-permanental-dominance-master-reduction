module

public import LiebMasterReductionLean.CircularMeans
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

open scoped ENNReal

def polar (f : ℂ → ℝ) (p : ℝ × ℝ) :=
  p.1 * f (Complex.polarCoord.symm p)

theorem polar_integrable {f : ℂ → ℝ} (hc : Continuous f) :
    IntegrableOn (polar f) polarCoord.target ↔ Integrable f := by
  have hh : Continuous (polar f) := by
    unfold polar
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have he : (∫⁻ p in polarCoord.target, ENNReal.ofReal ‖polar f p‖) =
      ∫⁻ z, ENNReal.ofReal ‖f z‖ := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have h : (0:ℝ) < p.1 := hp.1
    dsimp only
    rw [polar,norm_mul,Real.norm_of_nonneg h.le,ENNReal.ofReal_mul h.le,smul_eq_mul]
  constructor
  · intro h
    exact ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr
      (he ▸ (hasFiniteIntegral_iff_norm _).mp h.2)⟩
  intro h
  refine ⟨hh.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [he]
  exact (hasFiniteIntegral_iff_norm _).mp h.2

theorem polar_angle (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, polar f (r,θ)) = π * (2*r * circleAverage f 0 r) := by
  have he (t : ℝ) : polar f (r,t) = r * f (circleMap 0 r t) := by
    simp [polar,Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo,integral_const_mul,circleAverage_eq_integral_add (-π),
    smul_eq_mul,intervalIntegral.integral_comp_add_right (fun t => f (circleMap 0 r t)),
    zero_add,show 2*π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos])]
  field_simp

theorem polar_integral {f : ℂ → ℝ} (hc : Continuous f) (hi : Integrable f) :
    IntegrableOn (circular f) (Ioi 0) ∧ (∫ z, f z) = π * ∫ t in Ioi 0, circular f t := by
  have hp := (polar_integrable hc).mpr hi
  rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
  have hg := hp.integral_prod_left
  simp_rw [polar_angle] at hg
  have he (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      (2*r)*circleAverage f 0 r = ((2:ℝ)*r^((2:ℝ)-1)) • circular f (r^(2:ℝ)) := by
    rw [smul_eq_mul,show (2:ℝ)-1=1 by norm_num,rpow_one,circular,rpow_two,sqrt_sq (le_of_lt hr)]
  constructor
  · apply (integrableOn_Ioi_comp_rpow_iff _ (two_ne_zero : (2:ℝ) ≠ 0)).mp
    rw [abs_of_pos two_pos]
    refine IntegrableOn.congr_fun (hg.div_const π) (fun r hr => ?_) measurableSet_Ioi
    rw [mul_div_cancel_left₀ _ pi_ne_zero, he r hr]
  have hh : (∫ p in polarCoord.target, polar f p) = ∫ z, f z :=
    Complex.integral_comp_polarCoord_symm f
  rw [← hh, polarCoord_target,Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hp]
  simp_rw [polar_angle]
  rw [integral_const_mul,← integral_comp_rpow_Ioi_of_pos (g := circular f) two_pos]
  exact congrArg (π * ·) (setIntegral_congr_fun measurableSet_Ioi he)

end Tilt
end Lieb
