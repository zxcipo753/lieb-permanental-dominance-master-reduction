module

public import LiebMasterReductionLean.Relabel
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

theorem schur (hi : ρ.IsIrreducible) (P : End ℂ V) (hc : ∀ g, P * ρ g = ρ g * P) :
    ∃ c : ℂ, P = c • (1 : End ℂ V) := by
  let f : ρ.IntertwiningMap ρ := ⟨P,hc⟩
  obtain ⟨c,hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ:=ρ)).2 f
  exact ⟨c,congrArg Representation.IntertwiningMap.toLinearMap hc.symm⟩

theorem degree_pos (hi : ρ.IsIrreducible) : 0 < ρ.character 1 := by
  rw [Representation.char_one]
  exact Nat.cast_pos.mpr (finrank_pos_iff.mpr (Reduction.irreducible_nontrivial hi))

variable [Fintype G]

def average (P : End ℂ V) := ∑ g : G, ρ g * P * ρ g⁻¹

omit [FiniteDimensional ℂ V] in
theorem average_commutes (P : End ℂ V) (h : G) :
    average ρ P * ρ h = ρ h * average ρ P := by
  unfold average
  rw [Finset.sum_mul,Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g * P * ρ g⁻¹ * ρ h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ρ (h*g) * P * ρ (h*g)⁻¹ * ρ h = _
  rw [mul_assoc,← map_mul,_root_.mul_inv_rev,inv_mul_cancel_right,map_mul]
  simp only [mul_assoc]

theorem average_eq (hi : ρ.IsIrreducible) (P : End ℂ V) :
    average ρ P = (((Fintype.card G : ℂ) * LinearMap.trace ℂ V P) *
      (ρ.character 1)⁻¹) • (1 : End ℂ V) := by
  obtain ⟨c,hc⟩ := schur ρ hi _ (average_commutes ρ P)
  have ht (g : G) : LinearMap.trace ℂ V (ρ g * P * ρ g⁻¹) = LinearMap.trace ℂ V P := by
    rw [LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have he := congrArg (LinearMap.trace ℂ V) hc
  rw [map_smul,LinearMap.trace_one,smul_eq_mul,← Representation.char_one ρ,
    average,map_sum] at he
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [hc,he,mul_inv_cancel_right₀ (degree_pos ρ hi).ne']

theorem average_character (hi : ρ.IsIrreducible) (P : End ℂ V) (g : G) :
    ∑ u : G, LinearMap.trace ℂ V (P * ρ (u⁻¹ * g * u)) =
      ((Fintype.card G : ℂ) * LinearMap.trace ℂ V P) * (ρ.character 1)⁻¹ * ρ.character g := by
  have he (u : G) : LinearMap.trace ℂ V (P * ρ (u⁻¹ * g * u)) =
      LinearMap.trace ℂ V ((ρ u * P * ρ u⁻¹) * ρ g) := by
    rw [map_mul ρ,map_mul ρ,← mul_assoc,LinearMap.trace_mul_comm]
    simp only [mul_assoc]
  simp_rw [he,← map_sum,← Finset.sum_mul]
  rw [← average,average_eq ρ hi,smul_mul_assoc,one_mul,map_smul]
  rfl

end Inertia
end Lieb
