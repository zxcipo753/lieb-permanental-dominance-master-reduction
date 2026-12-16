module

public import LiebMasterReductionLean.SignedAll

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
open scoped QuotientGroup
namespace Reduction

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

/-- The character of an invariant subspace and its quotient add to the
original character. A linear section suffices, with no equivariance needed. -/
theorem character_add (W : Subrepresentation ρ) (g : G) :
    ρ.character g = W.toRepresentation.character g + W.quotient.character g := by
  let U := W.toSubmodule
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective U.mkQ
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  have hq (y) : U.mkQ (s y) = y := LinearMap.congr_fun hs y
  let p := LinearMap.codRestrict U (LinearMap.id - s ∘ₗ U.mkQ) (by
    intro v
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ _ = 0
    rw [LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_sub,hq,sub_self])
  have he (v : V) : U.subtype (p v) = v - s (U.mkQ v) := rfl
  have h₁ : p ∘ₗ (ρ g ∘ₗ U.subtype) = W.toRepresentation g := by
    ext v
    change U.subtype (p (ρ g ↑v)) = ρ g ↑v
    have ht : U.mkQ (ρ g ↑v) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr (W.apply_mem_toSubmodule g v.property)
    rw [he,ht,map_zero,sub_zero]
  have h₂ : (U.mkQ ∘ₗ ρ g) ∘ₗ s = W.quotient g := by
    apply LinearMap.ext
    intro v
    have hv (x : V) : U.mkQ (ρ g x) = W.quotient g (U.mkQ x) := rfl
    change U.mkQ (ρ g (s v)) = W.quotient g v
    rw [hv]
    rw [hq]
  have hh : ρ g = (ρ g ∘ₗ U.subtype) ∘ₗ p + (ρ g ∘ₗ s) ∘ₗ U.mkQ := by
    ext v
    simp only [LinearMap.add_apply,LinearMap.comp_apply,he,map_sub,sub_add_cancel]
  unfold Representation.character
  rw [hh,map_add,LinearMap.trace_comp_comm' p,LinearMap.trace_comp_comm' U.mkQ,h₁,
    ← LinearMap.comp_assoc,h₂]

end Reduction
end Lieb
