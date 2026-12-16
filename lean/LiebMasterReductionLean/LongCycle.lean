module
public import LiebMasterReductionLean.EightQuotient

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

/-- A cycle longer than half the degree forces primitivity after fixing one point. -/
theorem long_prime_step (ht : IsPreprimitive H I) (hp : p.Prime)
    (hl : p < Nat.card I) (hu : Nat.card I < 2*p) (hd : p ∣ Nat.card H) :
    IsMultiplyPreprimitive H I 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have he := (orderOf_injective H.subtype H.subtype_injective g).trans hg
  change orderOf g.val = p at he
  have hcy := Perm.isCycle_of_prime_order' (σ := g.val) (he.symm ▸ hp)
    (by rw [he,← Nat.card_eq_fintype_card]; exact hu)
  have hm := Set.ncard_add_ncard_compl (g.val.supportFinset : Set I)
  rw [Set.ncard_coe_finset,← hcy.orderOf,he] at hm
  apply ht.is_two_preprimitive (s := (g.val.supportFinset : Set I)ᶜ)
    (n := Nat.card I - p - 1) (by omega) (by have := hp.two_le; omega)
  have := Perm.isPretransitive_of_isCycle_mem hcy g.property
  apply IsPreprimitive.of_prime_card
  convert hp using 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← he,hcy.orderOf]
  apply congr_arg
  ext x
  simp [SubMulAction.mem_ofFixingSubgroup_iff]

omit [Fintype I] in
/-- If a transitive normal subgroup acts freely then the number of fixed points of
a point stabilizer element divides the degree. In regular coordinates these points
are exactly the elements fixed by conjugation. -/
theorem regular_fixes {N : Subgroup H} [N.Normal] {i : I}
    (hb : Function.Bijective fun x : N => x.val.val i)
    (g : H) (hg : g.val i = i) :
    Nat.card (Function.fixedPoints g.val) ∣ Nat.card I := by
  let C := (MulAut.conjNormal g).toMonoidHom.eqLocus (MonoidHom.id N)
  have iffC (x : N) : x ∈ C ↔ g.val (x.val.val i) = x.val.val i := by
    change (MulAut.conjNormal g) x = x ↔ _
    rw [← hb.1.eq_iff]
    change g.val (x.val.val (g.val⁻¹ i)) = _ ↔ _
    rw [show g.val⁻¹ i = i from g.val.symm_apply_eq.mpr hg.symm]
  let e := Equiv.ofBijective _ hb
  let r : C ≃ Function.fixedPoints g.val := e.subtypeEquiv iffC
  rw [← Nat.card_congr r,← Nat.card_congr e]
  exact C.card_subgroup_dvd_card

theorem long_prime_not_regular {N : Subgroup H} [N.Normal] (hp : p.Prime)
    (hl : p+2 ≤ Nat.card I) (hu : Nat.card I < 2*p) (hd : p ∣ Nat.card H)
    (hb : ∀ i : I, Function.Bijective fun x : N => x.val.val i) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : orderOf g.val = p := (orderOf_injective H.subtype H.subtype_injective g).trans hg
  have hcy := Perm.isCycle_of_prime_order' (σ := g.val) (he.symm ▸ hp)
    (by rw [he,← Nat.card_eq_fintype_card]; exact hu)
  have hc : Nat.card (Function.fixedPoints g.val) = Nat.card I - p := by
    rw [Nat.card_eq_fintype_card,Perm.card_fixedPoints,Perm.sum_cycleType,
      ← hcy.orderOf,he,Nat.card_eq_fintype_card]
  obtain ⟨⟨i,hi⟩,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card (Function.fixedPoints g.val) by omega)
  have hdv := regular_fixes (hb i) g hi
  rw [hc] at hdv
  have ht := Nat.dvd_sub hdv (dvd_refl (Nat.card I-p))
  rw [show Nat.card I - (Nat.card I - p) = p by omega] at ht
  rcases hp.eq_one_or_self_of_dvd _ ht with h|h <;> omega

end Lieb.Reduction
