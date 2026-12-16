module

public import LiebMasterReductionLean.Multiplicity

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
open Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {N : Subgroup H} [N.Normal]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ H V} {σ : Representation ℂ N W}

theorem homogeneous (N : Subgroup H) [N.Normal] [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (τ : Representation ℂ N U) (m : ℕ), τ.IsIrreducible ∧ 0 < m ∧
        (∀ g : H, translate τ.character g = τ.character) ∧
        (∀ n : N, ρ.character n.val = (m : ℂ) * τ.character n) := by
  have : Nontrivial V := irreducible_nontrivial hi
  obtain ⟨U,a,b,d,τ,hτ,hp'⟩ := exists_component (restricted ρ N)
  have ht := no_proper_inertia hm hi hp hf hτ hp'
  have he := entire_component hm hi hp hf hτ hp'
  have hx := multiple (restricted ρ N) τ hτ he
  refine ⟨U,a,b,d,τ,_,hτ,?_,?_,hx⟩
  · by_contra! h
    have h₀ := hx 1
    change ρ.character 1 = _ at h₀
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at h₀
    exact (degree_pos ρ hi).ne' h₀
  · intro g
    exact show g ∈ stabilizer τ.character from ht.symm ▸ Subgroup.mem_top g

end Inertia
end Lieb
