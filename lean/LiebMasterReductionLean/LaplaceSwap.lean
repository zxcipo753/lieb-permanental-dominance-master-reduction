module

public import LiebMasterReductionLean.LaplaceLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Filter
theorem delta_estimate {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    0 ≤ delta a b t ∧ delta a b t ≤ b*exp (-t) := by
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht.le)
  have h₂ : exp (-a*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h₃ : exp (-a*t)-exp (-b*t) ≤ b*t := by linarith only [h₂,add_one_le_exp (-b*t)]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h₁),?_⟩
  refine (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ exp (-t)/t by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {a b : (Fin n → ℂ) → ℝ} {m : ℝ}

def weighted (a b : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (t : ℝ) :=
  delta (a z) (b z) t * gaussian z

theorem weighted_int (ha : ∀ z, 0 ≤ a z) (hab : ∀ z, a z ≤ b z) (hi : Mean b m)
    (h₁ : Continuous a) (h₂ : Continuous b) :
    Integrable (Function.uncurry (weighted a b))
      (volume.prod (volume.restrict (Ioi 0))) := by
  refine (hi.integrable.mul_prod (integrableOn_exp_neg_Ioi 0)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hg := (gaussian_cont (I:=Fin n)).measurable
    unfold Function.uncurry weighted delta
    fun_prop
  rw [← Measure.restrict_univ (μ:=(volume : Measure (Fin n → ℂ))),Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume)
    (MeasurableSet.univ.prod measurableSet_Ioi)] with z hz
  have ht : 0 < z.2 := hz.2
  have h := delta_estimate (ha z.1) (hab z.1) ht
  have hg := (gaussian_pos z.1).le
  simp only [Function.uncurry,weighted,Real.norm_of_nonneg (mul_nonneg h.1 hg)]
  exact (mul_le_mul_of_nonneg_right h.2 hg).trans_eq (mul_right_comm _ _ _)

/-- The exponential transform of a log difference. The integrable
majorant has the first moment of the larger quadratic as its mass. -/
theorem swap (ha : ∀ z, 0 ≤ a z) (hab : ∀ z, a z ≤ b z) (hi : Mean b m)
    (h₁ : Continuous a) (h₂ : Continuous b) {A B : ℝ → ℝ}
    (hA : ∀ t, 0 < t → Mean (fun z => exp (-a z*t)) (A t))
    (hB : ∀ t, 0 < t → Mean (fun z => exp (-b z*t)) (B t)) :
    expected (fun z => log (1+b z) - log (1+a z)) =
      ∫ t in Ioi 0, exp (-t)/t*(A t-B t) := by
  have hw (z) : (log (1+b z)-log (1+a z))*gaussian z =
      ∫ t in Ioi 0, weighted a b z t := by
    simp only [weighted,integral_mul_const,log_delta (ha z) (hab z)]
  simp only [expected,hw]
  rw [integral_integral_swap (f:=weighted a b) (weighted_int ha hab hi h₁ h₂)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact (((hA t ht).sub (hB t ht)).mul (exp (-t)/t)).value

end Laplace
end Lieb
