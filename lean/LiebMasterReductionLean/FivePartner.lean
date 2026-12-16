module

public import LiebMasterReductionLean.EightQuotient

/-! A five-letter orbit forces a disjoint orbit of at least nine letters.
Its image is a quotient of that larger image. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem five_image_facts (hc : Fintype.card I = 5) (ha : alternatingGroup I ≤ H) :
    NoCommutingNormals H ∧ (Nat.card H = 60 ∨ Nat.card H = 120) := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hn : Nat.card I = 5 := Nat.card_eq_fintype_card.trans hc
  rcases giant_dichotomy ha with rfl|rfl
  · exact ⟨alternating_no_commuting hn.ge,Or.inl (by rw [nat_card_alternatingGroup,hn]; decide)⟩
  refine ⟨?_,Or.inr (by rw [Subgroup.card_top,Nat.card_perm,hn]; decide)⟩
  intro A B hA hB h
  let e := (Subgroup.topEquiv (G := Perm I)).toMonoidHom
  have hs : Function.Surjective e := Subgroup.topEquiv.surjective
  have he := symmetric_no_commuting hn.ge (A.map e) (B.map e) (hA.map e hs) (hB.map e hs)
    (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact (h a ha b hb).map e)
  simpa only [Subgroup.map_eq_bot_iff_of_injective _
    (show Function.Injective e from Subgroup.topEquiv.injective)] using he

omit [DecidableEq I] in
theorem small_five_quotient {Q : Type} [Group Q] [Finite Q] (ht : IsPreprimitive H I)
    (hl : 5 ≤ Fintype.card I) (hu : Fintype.card I ≤ 8)
    (f : H →* Q) (hs : Function.Surjective f) (hn : ¬ IsCyclic Q)
    (hq : Nat.card Q = 60 ∨ Nat.card Q = 120) : Function.Injective f := by
  by_cases h6 : Fintype.card I = 6
  · by_contra hi
    have hk := six_normal_large h6 ht f.ker (mt f.ker_eq_bot_iff.mp hi)
    have hm := Nat.mul_le_mul hk (show 60 ≤ Nat.card Q by omega)
    rw [Subgroup.card_ker_mul_card_of_surjective hs] at hm
    have hc := Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α := I),h6,show Nat.factorial 6 = 720 by decide] at hc
    omega
  by_cases h8 : Fintype.card I = 8
  · exact eight_quotient h8 ht f hs hn (by omega) (by omega)
  have hp : (Nat.card I).Prime := by
    rw [Nat.card_eq_fintype_card]
    rcases (show Fintype.card I = 5 ∨ Fintype.card I = 7 by omega) with h|h <;> rw [h] <;> decide
  exact prime_quotient_injective hp f hs hn

variable [Nonempty I]

theorem Minimal.five_partner (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty) (he : Fintype.card (orbit H i) = 5) :
    ∃ j : I, Disjoint (orbit H i) (orbit H j) ∧ 9 ≤ Fintype.card (orbit H j) ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict := by
  have ht := h.profile.primitive i (by omega)
  obtain ⟨hn,hcard⟩ := five_image_facts he (h.five_orbit i he)
  have : Nontrivial (orbitAction H i).range := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨Q,_,_,f,hf,hq,hk⟩ := h.noncyclic_image i hc (orbitAction H i).rangeRestrict
    (orbitAction H i).rangeRestrict_surjective (MonoidHom.ker_rangeRestrict _)
  have hp : (Nat.card (orbit H i)).Prime := by rw [Nat.card_eq_fintype_card,he]; decide
  have hi := prime_quotient_injective hp f hf hq
  obtain ⟨j,hd,q,hs,heq⟩ := factor_complement (orbit_invariant H i)
    (orbitAction H i).rangeRestrict (orbitAction H i).rangeRestrict_surjective hn
    (fun g hg => hi ((hk g hg).trans (map_one f).symm))
  refine ⟨j,hd,?_,q,hs,heq⟩
  by_contra! hu
  have hnc : ¬ IsCyclic (orbitAction H i).range := fun _ => hq (isCyclic_of_surjective f hf)
  have hj := small_five_quotient (h.profile.primitive j (by omega)) (h.profile.size j)
    (by omega) q hs hnc hcard
  apply h.distinct_kernels hb ⟨i,mem_orbit_self i⟩ hd (orbit_invariant H i) (orbit_invariant H j)
  change (orbitAction H i).ker = (orbitAction H j).ker
  rw [← MonoidHom.ker_rangeRestrict,← heq,MonoidHom.ker_comp_of_injective _ q hj,
    MonoidHom.ker_rangeRestrict]

omit [DecidableEq I] [Nonempty I] in
theorem disjoint_orbit_bound (i j : I) (hd : Disjoint (orbit H i) (orbit H j)) :
    Fintype.card (orbit H i) + Fintype.card (orbit H j) ≤ Fintype.card I := by
  rw [← Fintype.card_sum]
  exact Fintype.card_le_of_injective _ (Subtype.val_injective.comp (Equiv.Set.union hd).symm.injective)

theorem Minimal.coupled_fourteen (h : Minimal H) (hb : SignedBlocks)
    (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    14 ≤ Fintype.card I := by
  rcases (h.maximal_degree hb i hc hm).eq_or_lt with he|he
  · have hp : (Nat.card (orbit H i)).Prime := by rw [Nat.card_eq_fintype_card,← he]; decide
    obtain ⟨j,hd,hj⟩ := h.prime_companion i hc hp
    have := disjoint_orbit_bound i j hd
    omega
  obtain ⟨j,hj⟩ := hc
  have hd : Disjoint (orbit H i) (orbit H j) := Set.disjoint_left.mpr
    (fun _ hx hy => hj (mem_orbit_trans (mem_orbit_symm.mp hy) hx))
  have := disjoint_orbit_bound i j hd
  have := h.profile.size j
  by_contra! hl
  have h₅ : Fintype.card (orbit H j) = 5 := by omega
  obtain ⟨k,hd',hk,_⟩ := h.five_partner hb j
    ⟨i,fun hx => Set.disjoint_left.mp hd (mem_orbit_self i) hx⟩ h₅
  have := disjoint_orbit_bound j k hd'
  omega

end Lieb.Reduction
