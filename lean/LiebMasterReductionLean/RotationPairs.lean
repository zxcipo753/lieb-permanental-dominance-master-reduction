module

public import LiebMasterReductionLean.RotationImage

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cell
variable {a : ℕ}

theorem reflect_except {b : ℕ} (d : Model a) (z : Fin b → Fin 3)
    (k : Fin b) (hz : z k = 0) :
    ∃ τ : Word a b, (∏ i, Perm.sign (τ i)) = 1 ∧
      d.rot ∘ z = τ * (d.rot ∘ z) * τ⁻¹ * (d.rot ∘ z)⁻¹ := by
  let s := ∏ _i ∈ Finset.univ.erase k, Perm.sign d.flip
  have hs : ∃ u : Perm (Fin a), Perm.sign u = s := by
    rcases Int.units_eq_one_or s with h|h
    · exact ⟨1,(map_one _).trans h.symm⟩
    exact ⟨d.flip,d.odd.trans h.symm⟩
  obtain ⟨u,hu⟩ := hs
  let τ : Word a b := fun i => if i = k then u else d.flip
  refine ⟨τ,?_,?_⟩
  · have e : ∏ i ∈ Finset.univ.erase k, Perm.sign (τ i) = s := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [show τ i = d.flip by simp [τ,(Finset.mem_erase.mp hi).1]]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),e,show τ k = u by simp [τ],hu,
      Int.units_mul_self]
  funext i
  by_cases h : i = k
  · subst i
    simp [hz,d.zero]
  simpa only [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,τ,ite_eq_right h] using
    (d.reflect (z i)).symm

end Cell

namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable {U : Subgroup (Perm (Fin a))}

variable [Fintype J] [DecidableEq J] [NeZero b] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V} {A : Joint a b J}

theorem rotation_off (d : Cell.Model a) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    {z : Fin b → Fin 3} (k : Fin b) (hz : z k = 0)
    {g : H} (hg : Subgroup.inclusion h g = c.baseWord a (d.rot ∘ z)) : ρ g = 1 := by
  obtain ⟨τ,ht,hu⟩ := Cell.reflect_except d z k hz
  exact c.base_commutator h (U:=alternatingGroup (Fin a)) he hm hi hp hf
    (c.rotation_image h d he hm hi hp hf) τ (d.rot ∘ z) ht (fun i => d.pos (z i))
    (fun i => d.pos (z i)) (hg.trans (congrArg _ hu))

end Components
end Lieb
