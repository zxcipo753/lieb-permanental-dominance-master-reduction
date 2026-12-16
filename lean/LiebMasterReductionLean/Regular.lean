module

public import LiebMasterReductionLean.ExpMoments

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

/-- Regularization of a squared linear form, with the constant value
at zero variance encoded in the first branch. -/
def U (x t : ℝ) : ℝ :=
  (if x*t ≤ 1 then exp (x*t/(1+x)) else x*t*exp (1/(1+x))) / (1+x)

theorem U_zero (t : ℝ) : U 0 t = 1 := by simp [U]

theorem U_pos {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 < U x t := by
  unfold U
  apply div_pos _ (by positivity)
  split
  · exact exp_pos _
  next h => exact mul_pos (zero_lt_one.trans (lt_of_not_ge h)) (exp_pos _)

theorem U_cont {x : ℝ} (_hx : 0 ≤ x) : Continuous (U x) := by
  unfold U
  refine Continuous.div_const (Continuous.if_le ?_ ?_ ?_ ?_ ?_) _
  all_goals first | fun_prop | (intro t ht; rw [ht,one_mul])

theorem U_mean_pos {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => U x t * exp (-t)) (Ioi 0) ∧
    (∫ t in Ioi 0, U x t * exp (-t)) = 1 := by
  let b := 1/x
  let d := -1/(1+x)
  let c := x*exp (1/(1+x))/(1+x)
  have hb : 0 < b := by unfold b; positivity
  have hd : d < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hg := (integrableOn_exp_mul_Ioi hd 0).div_const (1+x)
  have hh := (weighted_exp hb.le).1.const_mul c
  have h₁ (t : ℝ) (ht : t ∈ Ioc 0 b) :
      U x t * exp (-t) = exp (d*t)/(1+x) := by
    have he : x*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hx).mp ht.2
    rw [U,ite_eq_left he,div_mul_eq_mul_div, ← exp_add]
    unfold d
    congr 2
    field_simp
    ring
  have h₂ (t : ℝ) (ht : t ∈ Ioi b) :
      U x t * exp (-t) = c * (t * exp (-t)) := by
    have he : 1 < x*t := by rw [mul_comm]; exact (div_lt_iff₀ hx).mp ht
    rw [U,ite_eq_right (not_le.mpr he)]
    unfold c
    ring
  obtain ⟨hi,he⟩ := split_mean (f := fun t => U x t * exp (-t)) hb.le hg hh h₁ h₂
  refine ⟨hi, he.trans ?_⟩
  simp only [integral_div,integral_exp_mul_Ioi hd, mul_zero, exp_zero,
    integral_const_mul, (weighted_exp hb.le).2]
  unfold c
  rw [show exp (d*b) = exp (1/(1+x))*exp (-b) by
    rw [← exp_add]; unfold d b; congr 1; field_simp; ring]
  unfold d b
  field_simp
  ring

theorem U_mean {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => U x t * exp (-t)) (Ioi 0) ∧
    (∫ t in Ioi 0, U x t * exp (-t)) = 1 := by
  rcases hx.eq_or_lt with he|he
  · subst x
    simpa only [U_zero, one_mul] using
      And.intro (integrableOn_exp_neg_Ioi 0) integral_exp_neg_Ioi_zero
  exact U_mean_pos he

end Tilt
end Lieb
