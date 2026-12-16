module

public import LiebMasterReductionLean.Polar

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology
open Metric MeromorphicOn

theorem squared_on_circle {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (h : z ∈ sphere (0:ℂ) |√t|) : ‖z‖ ^ 2 = t := by
  rw [mem_sphere,dist_zero_right,abs_of_nonneg (sqrt_nonneg t)] at h
  rw [h,sq_sqrt ht]

theorem circular_mul (f : ℂ → ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    circular (fun z => f z * g (‖z‖^2)) t = circular f t * g t := by
  rw [mul_comm]
  change _ = g t • circleAverage f 0 (√t)
  rw [← circleAverage_smul]
  refine circleAverage_congr_sphere fun z hz => ?_
  simp only [Pi.smul_apply,smul_eq_mul,squared_on_circle ht hz,mul_comm]

theorem polar_product {f : ℂ → ℝ} {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun z : ℂ => f z * g (‖z‖^2))) :
    IntegrableOn (fun t => circular f t * g t) (Ioi 0) ∧
      (∫ z : ℂ, f z * g (‖z‖^2)) = π * ∫ t in Ioi 0, circular f t * g t := by
  obtain ⟨h₁,h₂⟩ := polar_integral (by fun_prop) hi
  have h : EqOn (circular (fun z => f z * g (‖z‖^2)))
      (fun t => circular f t * g t) (Ioi 0) := fun _ ht => circular_mul f g (le_of_lt ht)
  rw [setIntegral_congr_fun measurableSet_Ioi h] at h₂
  exact ⟨h₁.congr_fun h measurableSet_Ioi,h₂⟩

theorem polar_radial {g : ℝ → ℝ} (hg : Continuous g) (hi : IntegrableOn g (Ioi 0)) :
    Integrable (fun z : ℂ => g (‖z‖^2)) ∧
    (∫ z : ℂ, g (‖z‖^2)) = π * ∫ t in Ioi 0, g t := by
  have h : Integrable (fun z : ℂ => g (‖z‖^2)) := by
    apply (polar_integrable (by fun_prop)).mp
    have he := (integrableOn_Ioi_comp_rpow_iff' g (by norm_num : (2:ℝ) ≠ 0)).mpr hi
    simp only [show (2:ℝ)-1=1 by norm_num,rpow_one,rpow_two,smul_eq_mul] at he
    have h₁ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π) :=
      (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [IntegrableOn,polarCoord_target, Measure.volume_eq_prod,← Measure.prod_restrict]
    unfold polar
    simpa only [Complex.norm_polarCoord_symm,sq_abs,mul_one]
      using he.mul_prod h₁
  refine ⟨h,?_⟩
  rw [(polar_integral (by fun_prop) h).2]
  apply congrArg (π * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact circleAverage_const_on_circle (fun z hz => congrArg g (squared_on_circle (le_of_lt ht) hz))

theorem LogMean.plane_comparison {f : ℂ → ℝ} (hf : LogMean f) {x : ℝ} (hx : 0 ≤ x)
    (h₁ : Integrable (fun z : ℂ => f z * (U x (‖z‖^2) * exp (-(‖z‖^2)))))
    (h₂ : Integrable (fun z : ℂ => f z * (‖z‖^2 * exp (-(‖z‖^2))))) :
    (∫ z : ℂ, f z * (U x (‖z‖^2) * exp (-(‖z‖^2)))) ≤
      ∫ z : ℂ, f z * (‖z‖^2 * exp (-(‖z‖^2))) := by
  have hl := polar_product (g := fun t => U x t * exp (-t)) hf.cont
    ((U_cont hx).mul continuous_id.neg.rexp) h₁
  have hr := polar_product (g := fun t => t * exp (-t)) hf.cont
    (by fun_prop) h₂
  rw [hl.2,hr.2]
  exact mul_le_mul_of_nonneg_left (hf.radial_comparison hx hl.1 hr.1) pi_pos.le

end Tilt
end Lieb
