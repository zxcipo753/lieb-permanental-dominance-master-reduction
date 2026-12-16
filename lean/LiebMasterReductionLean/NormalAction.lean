module

public import LiebMasterReductionLean.ProjectionProduct

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

omit [FiniteDimensional ℂ V] in
theorem precompose (hi : ρ.IsIrreducible) (u : G ≃* G) :
    Representation.IsIrreducible (ρ.comp u.toMonoidHom) := by
  let τ : Representation ℂ G V := ρ.comp u.toMonoidHom
  have : Nontrivial V := Reduction.irreducible_nontrivial hi
  have : Nontrivial (Subrepresentation τ) :=
    ⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩
  change τ.IsIrreducible
  refine ⟨fun W => ?_⟩
  let U : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨k,rfl⟩ := u.surjective g
        exact W.apply_mem_toSubmodule k hx }
  rcases eq_bot_or_eq_top U with h|h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun Y : Subrepresentation ρ => Y.toSubmodule) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun Y : Subrepresentation ρ => Y.toSubmodule) h))

variable {N : Subgroup G} [N.Normal] [Fintype N]

def restricted (ρ : Representation ℂ G V) (N : Subgroup G) : Representation ℂ N V :=
  ρ.comp N.subtype

def translate (f : N → ℂ) (u : G) : N → ℂ := fun n => f (MulAut.conjNormal u n)

def stabilizer (f : N → ℂ) : Subgroup G where
  carrier := {g | translate f g = f}
  one_mem' := by funext k; simp [translate]
  mul_mem' := by
    intro g h hg hh
    change translate f g = f at hg
    change translate f h = f at hh
    change translate f (g*h) = f
    funext k
    exact (congrArg f (show MulAut.conjNormal (g*h) k =
      MulAut.conjNormal g (MulAut.conjNormal h k) by rw [map_mul]; rfl)).trans
        ((congrFun hg _).trans (congrFun hh _))
  inv_mem' := by
    intro g hg
    change translate f g = f at hg
    change translate f g⁻¹ = f
    funext k
    unfold translate
    rw [← congrFun hg (MulAut.conjNormal g⁻¹ k)]
    simp [translate]

omit [FiniteDimensional ℂ V] in
theorem translate_project (f : N → ℂ) (u : G) :
    projection f (restricted ρ N) * ρ u = ρ u * projection (translate f u) (restricted ρ N) := by
  have ht : translate f u 1 = f 1 := by simp [translate]
  rw [projection,projection,ht,smul_mul_assoc,mul_smul_comm,element,element,Finset.sum_mul,Finset.mul_sum]
  apply congrArg (_ • ·)
  symm
  apply Fintype.sum_equiv (MulAut.conjNormal u : MulAut N).toEquiv
  intro n
  change ρ u * (f (MulAut.conjNormal u n⁻¹) • ρ n.val) =
    f ((MulAut.conjNormal u n)⁻¹) • ρ (MulAut.conjNormal u n).val * ρ u
  rw [map_inv,mul_smul_comm,smul_mul_assoc,← map_mul ρ,← map_mul ρ,
    MulAut.conjNormal_apply,inv_mul_cancel_right]

end Inertia
end Lieb
