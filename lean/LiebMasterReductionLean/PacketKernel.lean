module

public import LiebMasterReductionLean.CosetReciprocal
public import LiebMasterReductionLean.MinimalOrbit

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
open Reduction
variable {a b d : ℕ} {J : Type}
  {H N : Subgroup (Perm (Letters a b J))}
  {V : Type} [AddCommGroup V] [Module ℂ V]

def base (p : H →* Perm (Fin b)) := p.ker.map H.subtype

theorem base_le (p : H →* Perm (Fin b)) : base p ≤ H := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

theorem base_iff (p : H →* Perm (Fin b)) (g : H) :
    g.val ∈ base p ↔ p g = 1 := by
  constructor
  · rintro ⟨h,hh,he⟩
    exact (Subtype.ext he : h = g) ▸ MonoidHom.mem_ker.mp hh
  exact fun h => ⟨g,MonoidHom.mem_ker.mpr h,rfl⟩

theorem base_strict {p : H →* Perm (Fin b)} (h : ∃ g, p g ≠ 1) :
    base p < H := by
  refine lt_of_le_not_ge (base_le p) ?_
  obtain ⟨g,hg⟩ := h
  exact fun ht => hg ((base_iff p g).mp (ht g.property))

def fiberEquiv (p : H →* Perm (Fin b)) (u : H) :
    base p ≃ {g : H // p g = p u} :=
  Equiv.ofBijective (fun n => ⟨u * Subgroup.inclusion (base_le p) n,by
    rw [map_mul,(base_iff p (Subgroup.inclusion (base_le p) n)).mp n.property,mul_one]⟩) (by
      constructor
      · intro i j e
        exact Subgroup.inclusion_injective (base_le p) (mul_left_cancel (congrArg Subtype.val e))
      · rintro ⟨g,hg⟩
        have hh : (u⁻¹*g).val ∈ base p := (base_iff p _).mpr (by rw [map_mul,map_inv,hg,inv_mul_cancel])
        refine ⟨⟨_,hh⟩,Subtype.ext ?_⟩
        exact mul_inv_cancel_left u g)

variable [Fintype J] [DecidableEq J]

theorem fiber_eq (ρ : Representation ℂ H V) (p : H →* Perm (Fin b)) (u : H) (C : Joint a b J) :
    (ρ.character 1)⁻¹ * ∑ g : H, (if p g = p u then ρ.character g * term C g.val else 0) =
      mass ρ (base_le p) u C := by
  rw [← Finset.sum_filter,Finset.sum_subtype _ (p:=fun g => p g = p u)
    (fun _ => by simp)]
  unfold mass
  apply congrArg ((ρ.character 1)⁻¹ * ·)
  symm
  apply Fintype.sum_equiv (fiberEquiv p u)
  intro n
  rfl

theorem immanant_split (ρ : Representation ℂ H V) (p : H →* Perm (Fin b)) (C : Joint a b J) :
    immanant ρ.character C =
      ∑ σ : Perm (Fin b), (ρ.character 1)⁻¹ * ∑ g : H,
        (if p g = σ then ρ.character g * term C g.val else 0) := by
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,immanant]

end Transfer
end Lieb
