module

public import LiebMasterReductionLean.NormalInertia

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

omit [FiniteDimensional ℂ V] in
theorem restrict_projection (U : Subrepresentation ρ) (f : G → ℂ)
    (hz : projection f ρ = 0) : projection f U.toRepresentation = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx := LinearMap.congr_fun hz (x : V)
  change U.toSubmodule.subtype (projection f U.toRepresentation x) = 0
  simp only [projection,element,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    LinearMap.zero_apply] at hx ⊢
  exact hx

theorem exists_component [Nontrivial V] :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : FiniteDimensional ℂ U)
      (τ : Representation ℂ G U), τ.IsIrreducible ∧ projection τ.character ρ ≠ 0 := by
  generalize hd : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule e)⟩
    by_cases hs : ρ.IsIrreducible
    · refine ⟨V,inferInstance,inferInstance,inferInstance,ρ,hs,?_⟩
      have he : projection ρ.character ρ = 1 := own_element ρ hs
      rw [he]
      exact one_ne_zero
    have hex : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra! h
      exact hs ⟨fun W => or_iff_not_imp_left.mpr (h W)⟩
    obtain ⟨W,hb,ht⟩ := hex
    have hu : W.toSubmodule ≠ ⊥ := fun e => hb (Subrepresentation.toSubmodule_injective e)
    have hv : W.toSubmodule ≠ ⊤ := fun e => ht (Subrepresentation.toSubmodule_injective e)
    have : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hu
    obtain ⟨U,u,v,t,τ,hτ,he⟩ := ih _ ((Submodule.finrank_lt hv).trans_eq hd) W.toRepresentation rfl
    exact ⟨U,u,v,t,τ,hτ,fun hz => he (restrict_projection ρ W _ hz)⟩

end Inertia
end Lieb
