module

public import LiebMasterReductionLean.Jacobian

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem exponential_jensen {h : (I → ℂ) → ℝ}
    (hi : Integrable (fun z => h z * gaussian z))
    (he : Integrable (fun z => exp (h z) * gaussian z)) :
    exp (∫ z, h z * gaussian z) ≤ ∫ z, exp (h z) * gaussian z := by
  let m := ∫ z, h z * gaussian z
  have hg := gaussian_integrable (I := I)
  have hl := (hi.sub (hg.const_mul m)).add hg
  have ht := integral_mono (hl.const_mul (exp m)) he (by
    intro z
    simp only [Pi.add_apply,Pi.sub_apply]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h z-m)) (exp_pos m).le
    rw [← exp_add,add_sub_cancel] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (gaussian_pos z).le])
  rw [integral_const_mul,integral_add' (hi.sub (hg.const_mul m)) hg,
    integral_sub' hi (hg.const_mul m),integral_const_mul,gaussian_total,mul_one] at ht
  change exp m * (m - m + 1) ≤ _ at ht
  simpa only [sub_self, zero_add, mul_one] using ht

def logRatio (a : I → ℝ) (z : I → ℂ) :=
  ∑ k, (log (1+a k) - a k * ‖z k‖^2)

theorem density_ratio {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (z : I → ℂ) :
    exp (logRatio a z) * gaussian z = (∏ i, (1+a i)) * gaussian (dilate a z) := by
  rw [logRatio,Real.exp_sum,gaussian,gaussian,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = (1+a i) * weight (↑(√(1+a i)) * z i)
  rw [weight,weight,scaled_norm (ha i),exp_sub,exp_log (by linarith [ha i])]
  rw [show -((1+a i)*‖z i‖^2) = -(‖z i‖^2) - a i * ‖z i‖^2 by ring,exp_sub]
  ring

theorem coordinate_square (i : I) :
    Integrable (fun z : I → ℂ => ‖z i‖^2 * gaussian z) ∧
      (∫ z : I → ℂ, ‖z i‖^2 * gaussian z) = 1 := by
  let v : I → ℂ := Pi.single i 1
  have hv : square v = 1 := by simp [v,square,Pi.single_apply,apply_ite norm,ite_pow]
  have hp (z : I → ℂ) : proj v z = z i := by simp [v,proj,dotProduct,Pi.single_apply]
  simpa only [hp,pow_one,Nat.factorial_one,Nat.cast_one] using projection_moment hv 1

theorem mean_logRatio (a : I → ℝ) :
    Integrable (fun z => logRatio a z * gaussian z) ∧
      (∫ z, logRatio a z * gaussian z) = -∑ k, (a k - log (1+a k)) := by
  let f := fun k (z : I → ℂ) => (log (1+a k) - a k * ‖z k‖^2) * gaussian z
  have hh (k) : Integrable (f k) ∧ (∫ z, f k z) = -(a k - log (1+a k)) := by
    have h₁ := (gaussian_integrable (I := I)).const_mul (log (1+a k))
    have h₂ := (coordinate_square k).1.const_mul (a k)
    unfold f
    simp only [sub_mul,mul_assoc]
    refine ⟨h₁.sub h₂, ?_⟩
    rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,
      gaussian_total,(coordinate_square k).2]
    ring
  simp only [logRatio,Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun k _ => (hh k).1),?_⟩
  rw [integral_finsetSum _ (fun k _ => (hh k).1),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (hh k).2

end Tilt
end Lieb
