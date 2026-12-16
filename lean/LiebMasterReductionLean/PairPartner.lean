module

public import LiebMasterReductionLean.PairLinked
public import LiebMasterReductionLean.GiantLines

/-! A giant top on pairs must come from a strictly larger orbit image. -/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {H : Subgroup (Perm I)} {i j : I}

theorem Minimal.distinct_covers (h : Minimal H) (hd : Disjoint (orbit H i) (orbit H j))
    {p : H →* Perm X} {q : H →* Perm Y}
    (hp : SquareCover (orbitAction H i) p) (hq : SquareCover (orbitAction H j) q) :
    p.ker ≠ q.ker := by
  intro hk
  let s := orbit H i
  let t := orbit H j
  have : Nonempty (s ⊕ t) := ⟨Sum.inl ⟨i,mem_orbit_self i⟩⟩
  let e := (Equiv.sumCongr (Equiv.Set.union hd).symm (Equiv.refl ↥(s ∪ t)ᶜ)).trans
    (Equiv.Set.sumCompl (s ∪ t))
  let r := action H (s ∪ t)ᶜ (fun g k => not_congr
    (or_congr (orbit_invariant H i g k) (orbit_invariant H j g k)))
  apply h.failure
  intro V _ _ _ ρ _ A ha
  refine delete_parts h.degree e (p := joint (orbitAction H i) (orbitAction H j))
    (q := r) ?_ ρ ha (hp.linked hq hk (ha.submatrix _))
  rintro g ((x|y)|z) <;> rfl

variable {b : ℕ} {u : orbit H i ≃ Fin b × Fin 2} {p : H →* Perm (Fin b)}

theorem Minimal.pair_supported_trivial (h : Minimal H) (hs : SignedBlocks) (hb : 5 ≤ b)
    (hp : ∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1)
    (ha : alternatingGroup (Fin b) ≤ p.range) :
    (outside H i).ker.map p = ⊥ := by
  let N := (outside H i).ker
  have h5 : 5 ≤ Nat.card (Fin b) := by simpa using hb
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hn : ¬ alternatingGroup (Fin b) ≤ N.map p := h.no_pair_top hs hb hp
  rcases giant_dichotomy ha with he|he
  · have ht : IsSimpleGroup p.range := by rw [he]; exact alternatingGroup.isSimpleGroup h5
    have : (N.map p.rangeRestrict).Normal :=
      Subgroup.Normal.map inferInstance _ p.rangeRestrict_surjective
    have hm : (N.map p.rangeRestrict).map p.range.subtype = N.map p := by
      rw [Subgroup.map_map]; rfl
    rw [← hm]
    rcases Subgroup.Normal.eq_bot_or_eq_top (N.map p.rangeRestrict) with hk|hk
    · rw [hk,Subgroup.map_bot]
    apply False.elim
    apply hn
    rw [← hm,hk,Subgroup.map_top,Subgroup.range_subtype,he]
  have : (N.map p).Normal := Subgroup.Normal.map inferInstance _ (MonoidHom.range_eq_top.mp he)
  by_contra he'
  exact hn (Perm.alternatingGroup_le_of_normal h5 ((Subgroup.nontrivial_iff_ne_bot _).mpr he'))

omit [Fintype I] [DecidableEq I] in
theorem top_no_commuting (hb : 5 ≤ b) (ha : alternatingGroup (Fin b) ≤ p.range) :
    NoCommutingNormals p.range := by
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h5 : 5 ≤ Nat.card (Fin b) := by simpa using hb
  rcases giant_dichotomy ha with h|h
  · rw [h]; exact alternating_no_commuting h5
  rw [h]
  intro A B hA hB hc
  let e := (Subgroup.topEquiv (G := Perm (Fin b))).toMonoidHom
  have hs : Function.Surjective e := Subgroup.topEquiv.surjective
  have he := symmetric_no_commuting h5 (A.map e) (B.map e) (hA.map e hs) (hB.map e hs)
    (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc',rfl⟩
      exact (hc a ha c hc').map e)
  simpa only [Subgroup.map_eq_bot_iff_of_injective _
    (show Function.Injective e from Subgroup.topEquiv.injective)] using he

theorem Minimal.pair_partner (h : Minimal H) (hs : SignedBlocks) (hb : 5 ≤ b)
    (hp : ∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1)
    (ha : alternatingGroup (Fin b) ≤ p.range) :
    ∃ j, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card p.range < Fintype.card (orbitAction H j).range ∧
      ∃ f : (orbitAction H j).range →* p.range, Function.Surjective f ∧
        f.comp (orbitAction H j).rangeRestrict = p.rangeRestrict := by
  have ht := h.pair_supported_trivial hs hb hp ha
  rw [Subgroup.map_eq_bot_iff] at ht
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k,l,hkl⟩ := exists_pair_ne (Fin b)
  obtain ⟨x,hx⟩ := blocks_transitive hp k l
  have : Nontrivial p.range := ⟨⟨p.rangeRestrict x,1,fun he =>
    hkl ((DFunLike.congr_fun (congrArg Subtype.val he) k).symm.trans hx)⟩⟩
  obtain ⟨j,hd,f,hf,he⟩ := factor_complement (orbit_invariant H i)
    p.rangeRestrict p.rangeRestrict_surjective (top_no_commuting hb ha) (by
      intro g hg
      apply Subtype.ext
      exact MonoidHom.mem_ker.mp (ht
        (show g ∈ (outside H i).ker from MonoidHom.mem_ker.mpr
          (Perm.ext fun a => Subtype.ext (hg _ a.property)))))
  refine ⟨j,hd,Fintype.card_lt_of_surjective_not_injective f hf ?_,f,hf,he⟩
  intro hi
  apply h.distinct_covers hd (SquareCover.pairs (by omega) hp) (SquareCover.single hs _)
  rw [← MonoidHom.ker_rangeRestrict,← he,MonoidHom.ker_comp_of_injective _ f hi,
    MonoidHom.ker_rangeRestrict]

end Lieb.Reduction
