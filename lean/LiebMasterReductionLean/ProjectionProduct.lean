module

public import LiebMasterReductionLean.CharacterProjection

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

omit [FiniteDimensional ℂ W] in
theorem element_product (f : G → ℂ) :
    element f ρ * element σ.character ρ =
      ∑ h : G, LinearMap.trace ℂ W (σ h⁻¹ * element f σ) • ρ h := by
  unfold element
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,map_sum,Finset.sum_smul]
  rw [Finset.sum_comm (f:=fun h g =>
    LinearMap.trace ℂ W (σ h⁻¹ * f (g⁻¹) • σ g) • ρ h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h =>
    LinearMap.trace ℂ W (σ h⁻¹ * f (g⁻¹) • σ g) • ρ h)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = LinearMap.trace ℂ W (σ (g*t)⁻¹ * f g⁻¹ • σ g) • ρ (g*t)
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,← map_mul σ,_root_.mul_inv_rev,
    inv_mul_cancel_right,map_smul,smul_eq_mul,← map_mul ρ,smul_smul]
  rfl

omit [FiniteDimensional ℂ W] in
theorem projection_product (f : G → ℂ) :
    projection f ρ * element σ.character ρ =
      ∑ h : G, LinearMap.trace ℂ W (σ h⁻¹ * projection f σ) • ρ h := by
  rw [projection,smul_mul_assoc,element_product,Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [projection,mul_smul_comm,map_smul,smul_eq_mul,smul_smul]

theorem idem (hi : σ.IsIrreducible) :
    projection σ.character ρ * projection σ.character ρ = projection σ.character ρ := by
  have hh : projection σ.character σ = 1 := own_element σ hi
  have he : projection σ.character ρ * element σ.character ρ = element σ.character ρ := by
    rw [projection_product,hh]
    simp only [mul_one]
    rfl
  conv_lhs => arg 2; rw [projection]
  rw [mul_smul_comm,he]
  rfl

theorem disjoint {U : Type} [AddCommGroup U] [Module ℂ U] (τ : Representation ℂ G U)
    (hi : σ.IsIrreducible) (hj : τ.IsIrreducible) (hd : τ.character ≠ σ.character) :
    projection τ.character ρ * projection σ.character ρ = 0 := by
  have hh : projection τ.character σ = 0 := by
    rw [projection,other_element σ τ hi hj hd,smul_zero]
  conv_lhs => arg 2; rw [projection]
  rw [mul_smul_comm,projection_product,hh]
  simp

end Inertia
end Lieb
