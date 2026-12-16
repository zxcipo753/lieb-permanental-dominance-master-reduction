module

public import LiebMasterReductionLean.OrbitProfile
public import LiebMasterReductionLean.SolvablePS4HWinClosure

/-!
# Obstructions on a maximal orbit

If every proper quotient is cyclic, each nontrivial normal subgroup contains
the derived group. Unless the derived group is abelian, this separates
the orbit from every larger image and forces a supported element.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

def ProperNoncyclic (G : Type) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧ ¬ IsCyclic (G ⧸ N)

theorem separating_normals {G : Type} [Group G] (hn : ¬ ProperNoncyclic G)
    (hd : ¬ IsMulCommutative (commutator G)) : NoCommutingNormals G := by
  have hc (N : Subgroup G) [N.Normal] (he : N ≠ ⊥) : commutator G ≤ N := by
    have : IsCyclic (G ⧸ N) := by
      by_contra h
      exact hn ⟨N,inferInstance,he,h⟩
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  intro A B hA hB h
  by_contra! hf
  apply hd
  exact isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (h x.val (hc A hf.1 x.property) y.val (hc B hf.2 y.property))

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem Minimal.profile (h : Minimal H) : OrbitProfile H :=
  h.profile_of LiebSolvable.hasPropertyP_S4

theorem Minimal.maximal_quotient [Nonempty I] (h : Minimal H) (hb : SignedBlocks)
    (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    IsMulCommutative (commutator (orbitAction H i).range) ∨
    ProperNoncyclic (orbitAction H i).range := by
  by_contra! hn
  obtain ⟨g,hg,hg'⟩ := h.supported_of_maximal hb i (separating_normals hn.2 hn.1) hm
  obtain ⟨Q,_,_,f,hf,hq,hk⟩ := h.noncyclic_image i hc (orbitAction H i).rangeRestrict
    (orbitAction H i).rangeRestrict_surjective (MonoidHom.ker_rangeRestrict _)
  apply hn.2
  refine ⟨f.ker,inferInstance,?_,?_⟩
  · intro he
    exact hg' (congrArg Subtype.val (f.ker_eq_bot_iff.mp he ((hk g hg).trans (map_one f).symm)))
  intro hcyc
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  exact hq (isCyclic_of_surjective e e.surjective)

end Lieb.Reduction
