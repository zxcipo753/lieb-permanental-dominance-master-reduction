module

public import LiebMasterReductionLean.SixNormals

/-! A maximal orbit image with no commuting nontrivial normal subgroups
has a nontrivial normal subgroup of index at least six. On six letters
this would exceed the order of any nongiant primitive group. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

omit [DecidableEq I] in
theorem six_separated (hc : Fintype.card I = 6) (ht : IsPreprimitive H I) :
    NoCommutingNormals H := by
  intro A B hA hB h
  by_contra! he
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have := transitive_normal (H := H) inferInstance B he.2
  let i := Classical.arbitrary I
  have hu : Function.Injective (fun a : A => a.val.val i) := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro j
    obtain ⟨b,rfl⟩ := exists_smul_eq B i j
    have hv (z : A) : z.val.val (b • i) = b.val.val (z.val.val i) :=
      DFunLike.congr_fun (congrArg Subtype.val (h z.val z.property b.val b.property).eq) i
    exact (hv x).trans ((congrArg b.val.val hxy).trans (hv y).symm)
  have hl := Fintype.card_le_of_injective _ hu
  have hh := six_normal_large hc ht A he.1
  rw [Nat.card_eq_fintype_card] at hh
  omega

variable [Nonempty I]

theorem Minimal.maximal_normal_bound (h : Minimal H) (hb : SignedBlocks)
    (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range)
    (ht : NoCommutingNormals (orbitAction H i).range) :
    ∃ N : Subgroup (orbitAction H i).range, N.Normal ∧ N ≠ ⊥ ∧
      6 * Nat.card N ≤ Nat.card (orbitAction H i).range := by
  obtain ⟨g,hg,hg'⟩ := h.supported_of_maximal hb i ht hm
  let p := (orbitAction H i).rangeRestrict
  let q := action H (orbit H i)ᶜ (fun u j => not_congr (orbit_invariant H i u j))
  let K := (orbitAction H i).ker ⊔ q.ker
  let π := QuotientGroup.mk' K
  have he : p.ker ≤ π.ker := by
    rw [MonoidHom.ker_rangeRestrict,QuotientGroup.ker_mk']
    exact le_sup_left
  let f := MonoidHom.liftOfSurjective p (orbitAction H i).rangeRestrict_surjective ⟨π,he⟩
  have hf : f.comp p = π := MonoidHom.liftOfRightInverse_comp ..
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K y
    exact ⟨p x,DFunLike.congr_fun hf x⟩
  refine ⟨f.ker,inferInstance,?_,?_⟩
  · have hk : p g ∈ f.ker := by
      rw [MonoidHom.mem_ker,← MonoidHom.comp_apply,hf]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact (show q.ker ≤ K from le_sup_right) (show g ∈ q.ker from
        MonoidHom.mem_ker.mpr (Perm.ext fun j => Subtype.ext (hg j.val j.property)))
    intro he
    rw [he,Subgroup.mem_bot] at hk
    exact hg' (congrArg Subtype.val hk)
  have hl : 6 ≤ Nat.card (H ⧸ K) := quotient_size
    (h.noncyclic_part ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i))
    (h.no_klein_part ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hl).trans_eq (Subgroup.card_ker_mul_card_of_surjective hs)

theorem Minimal.maximal_degree (h : Minimal H) (hb : SignedBlocks)
    (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    7 ≤ Fintype.card (orbit H i) := by
  have hd := h.profile.size i
  have ha : ¬ alternatingGroup (orbit H i) ≤ (orbitAction H i).range := by
    intro he
    obtain ⟨j,_,hj⟩ := h.giant_larger hb i hc (by rwa [Nat.card_eq_fintype_card]) he
    exact hj.not_ge (hm j)
  by_contra! hl
  have hn : Fintype.card (orbit H i) ≠ 5 := fun he => ha (h.five_orbit i he)
  have he : Fintype.card (orbit H i) = 6 := by omega
  have ht := h.primitive_six_nine i (.inl he)
  obtain ⟨N,hN,hne,hbound⟩ := h.maximal_normal_bound hb i hc hm (six_separated he ht)
  have := six_normal_large he ht N hne
  have := six_nongiant_bound he ha
  omega

end Lieb.Reduction
