module

public import LiebMasterReductionLean.CyclicFiber
public import LiebMasterReductionLean.GiantLines

/-!
# The maximal orbit image cannot be a natural giant of degree at least five
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)} [Nonempty I]

theorem Minimal.noncyclic_image (h : Minimal H) (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    {T : Type} [Group T] (p : H →* T) (hs : Function.Surjective p)
    (hk : p.ker = (orbitAction H i).ker) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : T →* Q),
      Function.Surjective f ∧ ¬ IsCyclic Q ∧
      ∀ g : H, (∀ j ∉ orbit H i, g.val j = j) → f (p g) = 1 := by
  let q := action H (orbit H i)ᶜ (fun u j => not_congr (orbit_invariant H i u j))
  let N := (orbitAction H i).ker ⊔ q.ker
  let π := QuotientGroup.mk' N
  have he : p.ker ≤ π.ker := by rw [hk,QuotientGroup.ker_mk']; exact le_sup_left
  let f := MonoidHom.liftOfSurjective p hs ⟨π,he⟩
  have hf : f.comp p = π := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨H ⧸ N,inferInstance,inferInstance,f,?_,h.noncyclic_part
    ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i),?_⟩
  · intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨p g,DFunLike.congr_fun hf g⟩
  · intro g hg
    rw [← MonoidHom.comp_apply,hf]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (show q.ker ≤ N from le_sup_right) (show g ∈ q.ker from MonoidHom.mem_ker.mpr (Perm.ext fun j =>
      Subtype.ext (hg j.val j.property)))

private theorem perm_quotient {J : Type} [Fintype J] [DecidableEq J] (hn : 5 ≤ Nat.card J)
    {Q : Type} [Group Q] [Finite Q] (f : Perm J →* Q) (hf : Function.Surjective f)
    (hc : ¬ IsCyclic Q) : Function.Injective f := by
  by_contra hi
  have : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hl := Perm.alternatingGroup_le_of_normal hn
    ((Subgroup.nontrivial_iff_ne_bot f.ker).mpr (mt f.ker_eq_bot_iff.mp hi))
  have hd := Subgroup.index_dvd_of_le hl
  rw [alternatingGroup.index_eq_two,Subgroup.index_ker,MonoidHom.range_eq_top.mpr hf,
    Subgroup.card_top] at hd
  exact hc (isCyclic_of_card_dvd_prime hd)

theorem Minimal.giant_larger (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty) (hn : 5 ≤ Nat.card (orbit H i))
    (ha : alternatingGroup (orbit H i) ≤ (orbitAction H i).range) :
    ∃ j, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card (orbitAction H i).range < Fintype.card (orbitAction H j).range := by
  have : Nontrivial (orbit H i) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases giant_dichotomy ha with he|he
  · have hs : IsSimpleGroup (orbitAction H i).range := by
      rw [he]
      exact alternatingGroup.isSimpleGroup hn
    by_contra! hh
    have ht := simple_no_commuting (h.orbit_nonabelian i)
    obtain ⟨g,hg,hg'⟩ : ∃ g : H, (∀ j ∉ orbit H i, g.val j = j) ∧ orbitAction H i g ≠ 1 := by
      by_contra! hk
      obtain ⟨j,hd,hj⟩ := h.larger_orbit_image hb i ht hk
      exact hj.not_ge (hh j hd)
    obtain ⟨Q,_,_,f,hf,hq,hk⟩ := h.noncyclic_image i hc (orbitAction H i).rangeRestrict
      (orbitAction H i).rangeRestrict_surjective (MonoidHom.ker_rangeRestrict _)
    rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h₁|h₁
    · exact hg' (congrArg Subtype.val (f.ker_eq_bot_iff.mp h₁ ((hk g hg).trans (map_one f).symm)))
    have : Subsingleton Q := ⟨fun x y => by
      obtain ⟨a,rfl⟩ := hf x
      obtain ⟨b,rfl⟩ := hf y
      exact (MonoidHom.mem_ker.mp (show a ∈ f.ker from h₁.symm ▸ Subgroup.mem_top _)).trans
        (MonoidHom.mem_ker.mp (show b ∈ f.ker from h₁.symm ▸ Subgroup.mem_top _)).symm⟩
    exact hq inferInstance
  · obtain ⟨Q,_,_,f,hf,hq,hk⟩ := h.noncyclic_image i hc (orbitAction H i)
      (MonoidHom.range_eq_top.mp he) rfl
    have hi := perm_quotient hn f hf hq
    have hker (g : H) (hg : ∀ j ∉ orbit H i, g.val j = j) : orbitAction H i g = 1 :=
      hi ((hk g hg).trans (map_one f).symm)
    have ht : NoCommutingNormals (orbitAction H i).range := by
      rw [he]
      intro A B ha hb hh
      let e := (Subgroup.topEquiv (G := Perm (orbit H i))).toMonoidHom
      have hs : Function.Surjective e := Subgroup.topEquiv.surjective
      have he' := symmetric_no_commuting hn (A.map e) (B.map e) (ha.map e hs) (hb.map e hs)
        (by
          rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
          exact (hh a ha b hb).map e)
      simpa only [Subgroup.map_eq_bot_iff_of_injective _ (show Function.Injective e from Subgroup.topEquiv.injective)] using he'
    exact h.larger_orbit_image hb i ht hker

end Lieb.Reduction
