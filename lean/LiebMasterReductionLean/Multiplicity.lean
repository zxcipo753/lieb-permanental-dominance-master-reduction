module

public import LiebMasterReductionLean.OneComponent

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

def dualSum := ∑ t : G, ρ.character t • σ t⁻¹

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem dual_commutes (u : G) : dualSum ρ σ * σ u = σ u * dualSum ρ σ := by
  rw [dualSum,Finset.sum_mul,Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (MulAut.conj u).toEquiv
  intro t
  change _ = ρ.character (u*t*u⁻¹) • σ (u*t*u⁻¹)⁻¹ * σ u
  rw [Representation.char_conj,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,
    smul_mul_assoc,mul_smul_comm,← map_mul σ,← map_mul σ,mul_assoc,
    inv_mul_cancel_right]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem projected_character (g : G) :
    LinearMap.trace ℂ V (projection σ.character ρ * ρ g) =
      (σ.character 1 * (Nat.card G : ℂ)⁻¹) * LinearMap.trace ℂ W (σ g * dualSum ρ σ) := by
  rw [projection,smul_mul_assoc,map_smul,smul_eq_mul,element,dualSum,
    Finset.sum_mul,Finset.mul_sum,map_sum,map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro t
  change _ = LinearMap.trace ℂ W (σ g * ρ.character (t*g) • σ (t*g)⁻¹)
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,← map_mul ρ,← map_mul σ,
    _root_.mul_inv_rev,mul_inv_cancel_left,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem multiple (hi : σ.IsIrreducible) (he : projection σ.character ρ = 1) (g : G) :
    ρ.character g = (finrank ℂ (σ.IntertwiningMap ρ) : ℂ) * σ.character g := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  obtain ⟨c,hc'⟩ := schur σ hi _ (dual_commutes ρ σ)
  have ht := congrArg (LinearMap.trace ℂ W) hc'
  rw [dualSum,map_sum,map_smul,smul_eq_mul,LinearMap.trace_one,← Representation.char_one σ] at ht
  simp only [map_smul,smul_eq_mul] at ht
  have hh := Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ
  change (Nat.card G : ℂ)⁻¹ * (∑ t, ρ.character t * LinearMap.trace ℂ W (σ t⁻¹)) = _ at hh
  rw [ht] at hh
  have hx := projected_character ρ σ g
  rw [he,one_mul,hc',mul_smul_comm,mul_one,map_smul,smul_eq_mul] at hx
  rw [← hh]
  change LinearMap.trace ℂ V (ρ g) = _ * LinearMap.trace ℂ W (σ g)
  rw [hx]
  ring

end Inertia
end Lieb
