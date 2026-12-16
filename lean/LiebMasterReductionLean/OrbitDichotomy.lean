module

public import LiebMasterReductionLean.AbelianOrbit

/-!
# The maximal orbit image in the intransitive case

A nonabelian simple image of maximal order would have a nontrivial supported
normal subgroup and hence act independently, contradicting minimality.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem simple_no_commuting {T : Type} [Group T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) : NoCommutingNormals T := by
  intro A B ha hb hc
  rcases Subgroup.Normal.eq_bot_or_eq_top A with h|rfl
  · exact Or.inl h
  rcases Subgroup.Normal.eq_bot_or_eq_top B with h|rfl
  · exact Or.inr h
  exact False.elim (hn (isMulCommutative_iff.mpr fun a b =>
    hc a (Subgroup.mem_top _) b (Subgroup.mem_top _)))

theorem Minimal.maximal_not_simple (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    ¬ IsSimpleGroup (orbitAction H i).range := by
  intro hi
  have hn := h.nonabelian_part ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i)
  obtain ⟨g,hg,hg'⟩ := h.supported_of_maximal hb i (simple_no_commuting hn) hm
  let p := (orbitAction H i).rangeRestrict
  let q := action H (orbit H i)ᶜ (fun u j => not_congr (orbit_invariant H i u j))
  have hn' : (q.ker.map p).Normal :=
    (inferInstance : q.ker.Normal).map p (orbitAction H i).rangeRestrict_surjective
  have hg₁ : g ∈ q.ker := MonoidHom.mem_ker.mpr (Perm.ext fun j =>
    Subtype.ext (hg j.val j.property))
  rcases Subgroup.Normal.eq_bot_or_eq_top (q.ker.map p) with he|he
  · have ht := Subgroup.mem_map_of_mem p hg₁
    rw [he,Subgroup.mem_bot] at ht
    exact hg' (congrArg Subtype.val ht)
  obtain ⟨k,hk⟩ := h.proper_support ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i)
  have ht : p k ∈ q.ker.map p := he.symm ▸ Subgroup.mem_top _
  obtain ⟨u,hu,hu'⟩ := Subgroup.mem_map.mp ht
  refine hk u ?_ (congrArg Subtype.val hu')
  intro j hj
  exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hu)
    (⟨j,hj⟩ : ↥(orbit H i)ᶜ))

theorem Minimal.orbit_alternative [Nonempty I] (h : Minimal H) (hb : SignedBlocks) :
    (∀ i j : I, ∃ g : H, g.val i = j) ∨
      (8 ≤ Fintype.card I ∧
        (∀ i : I, 4 ≤ Fintype.card (orbit H i) ∧ ¬ IsMulCommutative (orbitAction H i).range) ∧
        ∃ i : I, ¬ IsSimpleGroup (orbitAction H i).range ∧
          ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) := by
  by_cases ht : ∀ i j : I, ∃ g : H, g.val i = j
  · exact Or.inl ht
  have hc (i : I) : (orbit H i)ᶜ.Nonempty := by
    by_contra hn
    have hall (j : I) : j ∈ orbit H i := by
      by_contra he
      exact hn ⟨j,he⟩
    exact ht (fun j k => mem_orbit_iff.mp (mem_orbit_trans (hall k) (mem_orbit_symm.mp (hall j))))
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j => Fintype.card (orbitAction H j).range) Finset.univ_nonempty
  have hn (j : I) : (orbit H j).Nonempty := ⟨j,mem_orbit_self j⟩
  have hx (j : I) := h.set_four _ (hn j) (orbit_invariant H j)
  have hm' (j : I) := hm j (Finset.mem_univ j)
  refine Or.inr ⟨?_,fun j => ⟨hx j,h.nonabelian_part (hn j) (hc j) (orbit_invariant H j)⟩,
    i,h.maximal_not_simple hb i (hc i) hm',hm'⟩
  rw [← Fintype.card_congr (Equiv.Set.sumCompl (orbit H i)),Fintype.card_sum]
  simpa only [← Nat.card_eq_fintype_card] using Nat.add_le_add (hx i) (h.set_four _ (hc i) (fun g k => not_congr (orbit_invariant H i g k)))

end Lieb.Reduction
