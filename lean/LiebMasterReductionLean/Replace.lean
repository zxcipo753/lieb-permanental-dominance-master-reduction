module

public import LiebMasterReductionLean.Condition

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem joint_eq {v : I → ℂ} (hv : square v = 1) (f : (I → ℂ) → ℝ) (g : ℝ → ℝ)
    (z : I → ℂ) (w : ℂ) :
    joint v (fun y => f y * g (‖proj v y‖^2)) (z,w) =
      (gaussian z / π) * (f (changeCoord v z w) * (g (‖w‖^2) * exp (-(‖w‖^2)))) := by
  simp only [joint,proj_change_unit hv,weight]
  ring

theorem replace_one {v : I → ℂ} (hv : square v = 1) {x : ℝ} (hx : 0 ≤ x)
    (f : (I → ℂ) → ℝ) (hf : ∀ z, LogMean (fun w => f (changeCoord v z w)))
    (hl : Integrable (fun z => f z * U x (‖proj v z‖^2) * gaussian z))
    (hr : Integrable (fun z => f z * ‖proj v z‖^2 * gaussian z)) :
    (∫ z, f z * U x (‖proj v z‖^2) * gaussian z) ≤ ∫ z, f z * ‖proj v z‖^2 * gaussian z := by
  obtain ⟨hi,h₁⟩ := condition hv hl
  obtain ⟨hj,h₂⟩ := condition hv hr
  rw [h₁,h₂,Measure.volume_eq_prod, integral_prod _ hi, integral_prod _ hj]
  apply integral_mono_ae hi.integral_prod_left hj.integral_prod_left
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with z hl' hr'
  change (∫ w, joint v (fun y => f y * U x (‖proj v y‖^2)) (z,w)) ≤
    ∫ w, joint v (fun y => f y * id (‖proj v y‖^2)) (z,w)
  change Integrable (fun w => joint v (fun y => f y * id (‖proj v y‖^2)) (z,w)) at hr'
  have hp := div_pos (gaussian_pos z) pi_pos
  have hu := isUnit_iff_ne_zero.mpr hp.ne'
  simp only [joint_eq hv f (U x),joint_eq hv f id,integral_const_mul] at hl' hr' ⊢
  exact mul_le_mul_of_nonneg_left ((hf z).plane_comparison hx
    ((integrable_const_mul_iff hu _).mp hl') ((integrable_const_mul_iff hu _).mp hr')) hp.le

theorem proj_analytic (u v z : I → ℂ) :
    AnalyticOnNhd ℂ (fun w => proj u (changeCoord v z w)) univ := by
  simp_rw [proj_change]
  intro w _
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)

end Tilt
end Lieb
