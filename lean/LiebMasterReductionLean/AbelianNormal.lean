module

public import LiebMasterReductionLean.InvariantScalar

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

theorem abelian_scalar [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hab : ∀ n m : N, n*m = m*n) :
    ∃ ξ : N →* ℂ, (∀ n : N, ρ n.val = ξ n • (1 : End ℂ V)) ∧
      (∀ g : H, ∀ n : N, ξ (MulAut.conjNormal g n) = ξ n) := by
  have : Nontrivial V := irreducible_nontrivial hi
  obtain ⟨U,a,b,d,τ,hτ,hp'⟩ := exists_component (restricted ρ N)
  have he := entire_component hm hi hp hf hτ hp'
  exact scalar_character ρ fun n =>
    central_scalar (restricted ρ N) τ hτ he n (hab n)

theorem abelian_commutator [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hab : ∀ n m : N, n*m = m*n) (g : H) (n : N) :
    ρ (g*n.val*g⁻¹*n.val⁻¹) = 1 := by
  obtain ⟨ξ,hξ,hg⟩ := abelian_scalar hm hi hp hf hab
  change ρ (↑(MulAut.conjNormal g n * n⁻¹ : N)) = 1
  rw [hξ,map_mul,hg,← map_mul,mul_inv_cancel,map_one,one_smul]

end Inertia
end Lieb
