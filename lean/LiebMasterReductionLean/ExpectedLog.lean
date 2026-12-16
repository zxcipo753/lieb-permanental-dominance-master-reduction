module

public import LiebMasterReductionLean.Regular

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

def shift (x t : ℝ) := log (U x ((1+x)*t)) + log (1+x)

theorem shift_low {x t : ℝ} (hx : 0 < x) (ht : t ≤ beta x) :
    shift x t = x*t := by
  have h : x*((1+x)*t) ≤ 1 := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < x*(1+x))).mp ht
  rw [shift,U,ite_eq_left h,log_div (exp_pos _).ne' (by positivity),sub_add_cancel,log_exp]
  field_simp

theorem shift_high {x t : ℝ} (hx : 0 < x) (ht : beta x < t) :
    shift x t = log t - log (beta x) + 1/(1+x) := by
  have h : 1 < x*((1+x)*t) := by
    rw [← mul_assoc, mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < x*(1+x))).mp ht
  have hb : 0 < beta x := by unfold beta; positivity
  have hp := hb.trans ht
  rw [shift, U, ite_eq_right h.not_ge, log_div (by positivity) (by positivity),sub_add_cancel,
    log_mul (by positivity) (exp_pos _).ne', log_exp, ← log_div hp.ne' hb.ne']
  unfold beta
  congr 2
  field_simp

theorem shift_mean {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => shift x t * exp (-t)) (Ioi 0) ∧
    (∫ t in Ioi 0, shift x t * exp (-t)) = phi x + log (1+x) := by
  have hb : 0 < beta x := by unfold beta; positivity
  have hg := (weighted_exp (le_refl 0)).1.const_mul x
  have hh := log_tail hb (by positivity : 0 ≤ 1/(1+x))
  obtain ⟨hi,he⟩ := split_mean (f := fun t => shift x t * exp (-t)) hb.le hg hh.1
    (fun _ ht => by dsimp only; rw [shift_low hx ht.2, mul_assoc])
    (fun _ ht => by dsimp only; rw [shift_high hx ht])
  refine ⟨hi, he.trans ?_⟩
  simp only [integral_const_mul, (weighted_exp (le_refl 0)).2,(weighted_exp hb.le).2,
    hh.2,neg_zero,exp_zero,phi_closed hx, closedForm,density]
  have hu : x*beta x = 1/(1+x) := by unfold beta; field_simp
  rw [← hu]
  ring

theorem log_U_mean {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => log (U x ((1+x)*t))*exp (-t)) (Ioi 0) ∧
      (∫ t in Ioi 0, log (U x ((1+x)*t))*exp (-t)) = phi x := by
  rcases hx.eq_or_lt with he|he
  · subst x
    simp [U_zero,phi_zero]
  obtain ⟨hi,h⟩ := shift_mean he
  have hg := (integrableOn_exp_neg_Ioi 0).const_mul (log (1+x))
  have heq (t : ℝ) : log (U x ((1+x)*t))*exp (-t) =
      shift x t * exp (-t) - log (1+x)*exp (-t) := by unfold shift; ring
  simp_rw [heq]
  refine ⟨hi.sub hg, ?_⟩
  rw [integral_sub hi hg,h,integral_const_mul,integral_exp_neg_Ioi_zero,mul_one,add_sub_cancel_right]

end Tilt
end Lieb
