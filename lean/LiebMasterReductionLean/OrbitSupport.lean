module

public import LiebMasterReductionLean.OrbitImages
public import LiebMasterReductionLean.OrbitQuotient

/-!
# Supported permutations on an orbit

If a quotient kills every permutation supported on a chosen invariant set,
it factors through a single orbit in the complement, provided the target has
no commuting nontrivial normal subgroups. In a minimal failure the resulting
map to the original orbit image must have a nontrivial kernel.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] (H : Subgroup (Perm I))

omit [Fintype I] [DecidableEq I] in
theorem orbit_invariant (i : I) (g : H) (k : I) :
    g.val k ∈ orbit H i ↔ k ∈ orbit H i := by
  change g • k ∈ orbit H i ↔ _
  exact ⟨fun h => by simpa using mem_orbit_of_mem_orbit g⁻¹ h, mem_orbit_of_mem_orbit g⟩

def orbitAction (i : I) : H →* Perm (orbit H i) :=
  action H _ (orbit_invariant H i)

variable {H}

omit [DecidableEq I] in
theorem factor_complement {T : Type} [Group T] [Nontrivial T]
    {s : Set I} (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s)
    (f : H →* T) (hf : Function.Surjective f) (ht : NoCommutingNormals T)
    (hk : ∀ g : H, (∀ i ∉ s, g.val i = i) → f g = 1) :
    ∃ i : I, Disjoint s (orbit H i) ∧ ∃ q : (orbitAction H i).range →* T,
      Function.Surjective q ∧ q.comp (orbitAction H i).rangeRestrict = f := by
  have h (g : H) (hg : ∀ i : ↥sᶜ, orbitAction H i.val g = 1) : f g = 1 := by
    apply hk g
    intro i hi
    have he := DFunLike.congr_fun (hg ⟨i,hi⟩) (⟨i,mem_orbit_self i⟩ : orbit H i)
    exact congrArg Subtype.val he
  obtain ⟨i,q,hq,he⟩ := factor_coordinate (fun i : ↥sᶜ => orbitAction H i.val) f hf ht h
  refine ⟨i.val,Set.disjoint_left.mpr ?_,q,hq,he⟩
  rintro _ h₁ ⟨g,rfl⟩
  exact i.property ((hs g i.val).mp h₁)

theorem Minimal.larger_orbit_image (h : Minimal H) (hb : SignedBlocks)
    (i : I) (ht : NoCommutingNormals (orbitAction H i).range)
    (hk : ∀ g : H, (∀ j ∉ orbit H i, g.val j = j) → orbitAction H i g = 1) :
    ∃ j : I, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card (orbitAction H i).range < Fintype.card (orbitAction H j).range := by
  obtain ⟨g,hg⟩ := h.moved i
  have : Nontrivial (orbitAction H i).range := by
    refine ⟨⟨(orbitAction H i).rangeRestrict g,1,fun he => hg ?_⟩⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val he)
      (⟨i,mem_orbit_self i⟩ : orbit H i))
  obtain ⟨j,hd,q,hq,he⟩ := factor_complement (orbit_invariant H i)
    (orbitAction H i).rangeRestrict (orbitAction H i).rangeRestrict_surjective ht
    (fun u hu => Subtype.ext (hk u hu))
  refine ⟨j,hd, Fintype.card_lt_of_surjective_not_injective q hq ?_⟩
  intro hi
  apply h.distinct_kernels hb ⟨i,mem_orbit_self i⟩ hd (orbit_invariant H i) (orbit_invariant H j)
  change (orbitAction H i).ker = (orbitAction H j).ker
  rw [← MonoidHom.ker_rangeRestrict, ← he, MonoidHom.ker_comp_of_injective _ q hi,
    MonoidHom.ker_rangeRestrict]

theorem Minimal.supported_of_maximal (h : Minimal H) (hb : SignedBlocks)
    (i : I) (ht : NoCommutingNormals (orbitAction H i).range)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    ∃ g : H, (∀ j ∉ orbit H i, g.val j = j) ∧ orbitAction H i g ≠ 1 := by
  by_contra! hk
  obtain ⟨j,_,hj⟩ := h.larger_orbit_image hb i ht hk
  exact hj.not_ge (hm j)

end Lieb.Reduction
