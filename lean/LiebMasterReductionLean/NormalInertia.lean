module

public import LiebMasterReductionLean.NormalAction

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

omit [FiniteDimensional ℂ V] in
theorem idempotent_scalar {c : ℂ} {E : End ℂ V}
    (hn : E ≠ 0) (he : E * E = E) (hc : E = c • 1) : E = 1 := by
  have hh : (c-1) • E = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    conv_lhs => arg 2; rw [← one_mul E]
    rw [← smul_mul_assoc,← hc,he]
  rw [(sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hn))] at hc
  simpa using hc

theorem no_proper_inertia [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hj : σ.IsIrreducible) (hn : projection σ.character (restricted ρ N) ≠ 0) :
    stabilizer σ.character = ⊤ := by
  by_contra ht
  apply hf
  refine descend hm ρ hi ht _ (idem _ σ hj) hn ?_ ?_ hp
  · intro n
    rw [translate_project,show translate σ.character n.val = σ.character from n.property]
  · intro g hg
    rw [translate_project,mul_assoc]
    let τ : Representation ℂ N W := σ.comp (MulAut.conjNormal g).toMonoidHom
    have ht : τ.IsIrreducible := precompose σ hj (MulAut.conjNormal g)
    have h₀ := disjoint (restricted ρ N) σ τ hj ht hg
    change ρ g * (projection τ.character (restricted ρ N) *
      projection σ.character (restricted ρ N)) = 0
    rw [h₀,mul_zero]

theorem entire_component [Nonempty I] (hm : Minimal H) (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hj : σ.IsIrreducible) (hn : projection σ.character (restricted ρ N) ≠ 0) :
    projection σ.character (restricted ρ N) = 1 := by
  have hs := no_proper_inertia hm hi hp hf hj hn
  have hc (g : H) : translate σ.character g = σ.character :=
    show g ∈ stabilizer σ.character from hs.symm ▸ Subgroup.mem_top g
  obtain ⟨c,hc'⟩ := schur ρ hi (projection σ.character (restricted ρ N))
    (fun g => by rw [translate_project,hc g])
  exact idempotent_scalar hn (idem _ σ hj) hc'

end Inertia
end Lieb
