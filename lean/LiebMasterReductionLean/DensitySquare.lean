module

public import LiebMasterReductionLean.AffineMean

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

def density (a : I → ℝ) (z : I → ℂ) := exp (-logRatio a z)

def mass (a : I → ℝ) := (∏ i, (1 - a i^2))⁻¹

def part (x : ℝ) (z : ℂ) := exp (-(1-x)*‖z‖^2) / (π*(1+x))

theorem part_mean {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    Integrable (part x) ∧ (∫ z, part x z) = (1-x^2)⁻¹ := by
  let g := fun t => exp (-(1-x)*t)/(π*(1+x))
  have he : -(1-x) < 0 := by linarith
  have hi : IntegrableOn g (Ioi 0) := (integrableOn_exp_mul_Ioi he 0).div_const _
  have h := polar_radial (g:=g) (by unfold g; fun_prop) hi
  refine ⟨h.1,h.2.trans ?_⟩
  unfold g
  rw [integral_div,integral_exp_mul_Ioi he,mul_zero,exp_zero]
  have h₀ := sub_pos.mpr hu
  have h₁ := add_pos_of_pos_of_nonneg zero_lt_one hx
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp

theorem product_density (ha : ∀ i, 0 ≤ a i) (z : I → ℂ) :
    density a z * gaussian z = ∏ i, part (a i) (z i) := by
  rw [density,logRatio,← Finset.sum_neg_distrib,exp_sum,gaussian,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [neg_sub,exp_sub,exp_log (add_pos_of_pos_of_nonneg zero_lt_one (ha i)),weight,part,
    div_mul_div_comm,← exp_add]
  rw [show a i * ‖z i‖^2 + -(‖z i‖^2) = -(1-a i)*‖z i‖^2 by ring,mul_comm (1+a i) π]

theorem density_mean (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i < 1) :
    Mean (density a) (mass a) := by
  constructor
  · simp_rw [product_density ha]
    exact Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i => part (a i))
      (fun i => (part_mean (ha i) (hu i)).1)
  simp_rw [product_density ha]
  rw [integral_fintype_prod_volume_eq_prod (fun i => part (a i)),mass,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => (part_mean (ha i) (hu i)).2

end Affine
end Lieb
