module

public import LiebMasterReductionLean.ComponentFaithful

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

theorem commuting_scalar [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hab : ∀ n m : N, ρ ((n*m : N).val) = ρ ((m*n : N).val)) :
    ∃ ξ : N →* ℂ, (∀ n : N, ρ n.val = ξ n • (1 : End ℂ V)) ∧
      (∀ g : H, ∀ n : N, ξ (MulAut.conjNormal g n) = ξ n) := by
  have : Nontrivial V := irreducible_nontrivial hi
  obtain ⟨U,a,b,d,τ,hτ,hp'⟩ := exists_component (restricted ρ N)
  have he := entire_component hm hi hp hf hτ hp'
  exact scalar_character ρ fun n => image_scalar (restricted ρ N) τ hτ he n (hab n)

omit [FiniteDimensional ℂ V] in
theorem scalar_injective [Nontrivial V] {x y : ℂ}
    (h : x • (1 : End ℂ V) = y • (1 : End ℂ V)) : x = y := by
  have e : (x-y) • (1 : End ℂ V) = 0 := by rw [sub_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right one_ne_zero)

end Inertia
end Lieb
