module

public import LiebMasterReductionLean.Radial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

def weight (z : ℂ) : ℝ := exp (-(‖z‖^2))/π

theorem weight_cont : Continuous weight := by unfold weight; fun_prop

theorem weight_pos (z : ℂ) : 0 < weight z := div_pos (exp_pos _) pi_pos

theorem radial_law {g : ℝ → ℝ} (hc : Continuous g)
    (hi : IntegrableOn (fun t => g t * exp (-t)) (Ioi 0)) :
    Integrable (fun z : ℂ => g (‖z‖^2) * weight z) ∧
    (∫ z : ℂ, g (‖z‖^2) * weight z) = ∫ t in Ioi 0, g t * exp (-t) := by
  have h := polar_radial (by fun_prop) hi
  simp only [weight, ← mul_div_assoc]
  refine ⟨h.1.div_const π,?_⟩
  rw [integral_div,h.2,mul_div_cancel_left₀ _ pi_ne_zero]

theorem unit_law : Integrable weight ∧ (∫ z, weight z) = 1 := by
  have h := radial_law (g := fun _ => 1) continuous_const
    (by simpa using integrableOn_exp_neg_Ioi 0)
  simpa only [one_mul,integral_exp_neg_Ioi_zero] using h

theorem mean_square :
    Integrable (fun z : ℂ => ‖z‖^2 * weight z) ∧
      (∫ z : ℂ, ‖z‖^2 * weight z) = 1 := by
  have h := radial_law continuous_id (weighted_exp (le_refl 0)).1
  simpa [id,(weighted_exp (le_refl 0)).2] using h

theorem log_law {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z : ℂ => log (U x ((1+x)*‖z‖^2)) * weight z) ∧
      (∫ z : ℂ, log (U x ((1+x)*‖z‖^2)) * weight z) = phi x := by
  have hc : Continuous (fun t => log (U x ((1+x)*t))) :=
    ((U_cont hx).comp (continuous_const.mul continuous_id)).log (fun _ => (U_pos hx _).ne')
  have h := radial_law hc (log_U_mean hx).1
  exact ⟨h.1,h.2.trans (log_U_mean hx).2⟩

variable {I : Type} [Fintype I]

def gaussian (z : I → ℂ) := ∏ i, weight (z i)

theorem gaussian_cont : Continuous (gaussian (I := I)) := by
  unfold gaussian
  exact continuous_finsetProd _ fun i _ => weight_cont.comp (continuous_apply i)

theorem gaussian_pos (z : I → ℂ) : 0 < gaussian z :=
  Finset.prod_pos fun _ _ => weight_pos _

theorem gaussian_integrable : Integrable (gaussian (I := I)) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => weight) (fun _ => unit_law.1)

theorem gaussian_total : (∫ z : I → ℂ, gaussian z) = 1 := by
  unfold gaussian
  rw [integral_fintype_prod_volume_eq_pow,unit_law.2,one_pow]

theorem gaussian_sum (z : I → ℂ) :
    gaussian z = exp (-(∑ i, ‖z i‖^2)) / π^(Fintype.card I) := by
  simp only [gaussian,weight,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,← Real.exp_sum,Finset.sum_neg_distrib]

end Tilt
end Lieb
