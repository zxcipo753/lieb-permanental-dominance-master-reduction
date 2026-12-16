module

public import LiebMasterReductionLean.LowGaussian

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
theorem band_prod (a : ℝ) :
    Integrable (Function.uncurry band)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (show AEStronglyMeasurable _ _ from
    (show Continuous (Function.uncurry band) by unfold Function.uncurry band; fun_prop).aestronglyMeasurable)).mpr
      ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact band_int hx.1
  refine (integrableOn_const (μ:=volume) (C:=√π) measure_Ioc_lt_top.ne).congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  have he (t : ℝ) : ‖band x t‖ = band x t :=
    norm_of_nonneg (by have := hx.1; unfold band; positivity)
  simp only [Function.uncurry,he,band_mean hx.1]

theorem root_diff {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioi 0, diff x t) = √π * √x := by
  have hs := integral_integral_swap (band_prod (√x))
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (band_horizontal hx ht).symm
  have h : (∫ u in Ioc 0 (√x), ∫ t in Ioi 0, band u t) =
      ∫ _ in Ioc 0 (√x), √π :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hu => band_mean hu.1
  rw [h,setIntegral_const,Real.volume_real_Ioc_of_le (sqrt_nonneg x),sub_zero,smul_eq_mul,mul_comm]

theorem diff_int {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (diff x) (Ioi 0) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [show diff 0 = fun _ => 0 by funext t; simp [diff]]
    exact integrable_zero _ _ _
  by_contra hi
  have h₁ : 0 < √π * √x := by positivity
  rw [← root_diff hx,integral_undef hi] at h₁
  exact lt_irrefl _ h₁

theorem diff_nn {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 ≤ diff x t :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sq_nonneg _)

end Low
end Lieb
