module

public import LiebMasterReductionLean.InertiaBound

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

def element (f : G → ℂ) (ρ : Representation ℂ G V) := ∑ g : G, f g⁻¹ • ρ g
def projection (f : G → ℂ) (ρ : Representation ℂ G V) :=
  (f 1 * (Nat.card G : ℂ)⁻¹) • element f ρ

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem central (u : G) :
    element σ.character ρ * ρ u = ρ u * element σ.character ρ := by
  rw [element,Finset.sum_mul,Finset.mul_sum]
  rw [← Equiv.sum_comp (MulAut.conj u).toEquiv (fun g => σ.character g⁻¹ • ρ g * ρ u)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change σ.character (u*g*u⁻¹)⁻¹ • ρ (u*g*u⁻¹) * ρ u = _
  rw [smul_mul_assoc,mul_smul_comm,← map_mul,← map_mul,inv_mul_cancel_right,
    _root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,Representation.char_conj]

theorem own_element (hi : ρ.IsIrreducible) :
    (ρ.character 1 * (Nat.card G : ℂ)⁻¹) • element ρ.character ρ = 1 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  obtain ⟨c,he⟩ := schur ρ hi _ (central ρ ρ)
  have ht := congrArg (LinearMap.trace ℂ V) he
  rw [element,map_sum,map_smul,smul_eq_mul,LinearMap.trace_one,← Representation.char_one ρ] at ht
  simp only [map_smul,smul_eq_mul] at ht
  have hh := Representation.char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at hh
  have he' : ∑ g : G, ρ.character g * ρ.character g⁻¹ = c * ρ.character 1 := by
    exact (Finset.sum_congr rfl fun g _ => mul_comm _ _).trans ht
  rw [he'] at hh
  rw [he,smul_smul,show ρ.character 1 * (Nat.card G : ℂ)⁻¹ * c = 1 by
    rw [← hh]; ring,one_smul]

omit [FiniteDimensional ℂ W] in
theorem other_element (hi : ρ.IsIrreducible) (hj : σ.IsIrreducible)
    (hd : σ.character ≠ ρ.character) : element σ.character ρ = 0 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hc
  obtain ⟨c,he⟩ := schur ρ hi _ (central ρ σ)
  have ht := congrArg (LinearMap.trace ℂ V) he
  rw [element,map_sum,map_smul,smul_eq_mul,LinearMap.trace_one,← Representation.char_one ρ] at ht
  simp only [map_smul,smul_eq_mul] at ht
  have hh := Representation.char_orthonormal ρ σ
  rw [ite_eq_right (fun he => hd (Representation.char_iso he.some))] at hh
  have he' : ∑ g : G, ρ.character g * σ.character g⁻¹ = c * ρ.character 1 := by
    exact (Finset.sum_congr rfl fun g _ => mul_comm _ _).trans ht
  rw [he'] at hh
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (inv_ne_zero hc))).resolve_right
    (degree_pos ρ hi).ne'
  rw [he,hz,zero_smul]

end Inertia
end Lieb
