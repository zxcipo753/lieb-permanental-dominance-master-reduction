module

public import LiebMasterReductionLean.SixNormals

/-! The order of a nongiant primitive permutation group on six letters.
No primitive-group catalogue is needed. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] {H : Subgroup (Perm I)}

theorem six_four_dvd (hc : Fintype.card I = 6) (ht : IsPreprimitive H I) :
    4 ∣ Nat.card H := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hcard (i : I) : Nat.card (stabilizer H i) * 6 = Nat.card H := by
    simpa only [index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α:=I),hc] using
      (stabilizer H i).card_mul_index
  have h6 := hcard (Classical.arbitrary I)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card H by omega)
  by_contra hn
  have hfix : IsEmpty (Function.fixedPoints g.val) := by
    constructor
    rintro ⟨i,hi⟩
    let x : stabilizer H i := ⟨g,mem_stabilizer_iff.mpr hi⟩
    have hx : orderOf x = 2 := (orderOf_injective (stabilizer H i).subtype
      (stabilizer H i).subtype_injective x).symm.trans hg
    have hd := orderOf_dvd_natCard x
    rw [hx] at hd
    have := hcard i
    omega
  let f := Perm.sign.comp H.subtype
  have he : f g = -1 := by
    have hp : g.val ^ 2 = 1 := congrArg Subtype.val (show g^2 = 1 from hg ▸ pow_orderOf_eq_one g)
    change Perm.sign g.val = _
    rw [Perm.sign_of_pow_two_eq_one hp,hc,Fintype.card_eq_zero]
    decide
  have hf : Function.Surjective f := by
    intro v
    rcases Int.units_eq_one_or v with hv|hv
    · exact ⟨1,(map_one f).trans hv.symm⟩
    exact ⟨g,he.trans hv.symm⟩
  have hh := Subgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at hh
  have hne : f.ker ≠ ⊥ := by
    intro h
    rw [h,Subgroup.card_bot] at hh
    have := Nat.card_pos (α:=stabilizer H (Classical.arbitrary I))
    omega
  have := transitive_normal (H:=H) inferInstance f.ker hne
  have hd := (stabilizer f.ker (Classical.arbitrary I)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α:=I),hc] at hd
  omega

theorem six_index (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (N : Subgroup H) (hu : Nat.card N ≤ 20) : Nat.card H ≤ N.index.factorial := by
  have he : N.normalCore = ⊥ := by
    by_contra hn
    have hl := six_normal_large hc ht N.normalCore hn
    exact hl.not_ge ((Nat.card_le_card_of_injective _
      (Subgroup.inclusion_injective N.normalCore_le)).trans hu)
  simpa only [he,Subgroup.index_bot] using N.index_normalCore_le_factorial_index

theorem six_two_cases (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (hh : Nat.card H = 12 ∨ Nat.card H = 24 ∨ Nat.card H = 48) : False := by
  let P : Sylow 2 H := Classical.arbitrary _
  let S : Subgroup H := P
  have hi : ¬ 2 ∣ S.index := P.not_dvd_index
  have hd : S.index ∣ 48 := S.index_dvd_card.trans (by rcases hh with h|h|h <;> rw [h] <;> decide)
  have hu : S.index ≤ 3 :=
    (by decide : ∀ n : Fin 49, n.val ∣ 48 → ¬ 2 ∣ n.val → n.val ≤ 3)
      ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 48) hd)⟩ hd hi
  have hn : S.index ≠ 1 := by
    intro h
    have he := S.card_mul_index
    rw [h,mul_one] at he
    obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
    have hd : 3 ∣ 2^k := by rw [← hk,show Nat.card P = Nat.card H from he]; omega
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have he := S.card_mul_index
  rw [show S.index = 3 by have : 0 < S.index := Nat.card_pos; omega] at he
  have hl := (six_index hc ht S (by omega)).trans (Nat.factorial_le hu)
  rw [show Nat.factorial 3 = 6 by decide] at hl
  omega

theorem six_three_cases (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (hh : Nat.card H = 36 ∨ Nat.card H = 72) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 H := Classical.arbitrary _
  let S : Subgroup H := P
  have hi : ¬ 3 ∣ S.index := P.not_dvd_index
  have hd : S.index ∣ 72 := S.index_dvd_card.trans (by rcases hh with h|h <;> rw [h]; decide)
  have hu : S.index ∣ 8 :=
    (by decide : ∀ n : Fin 73, n.val ∣ 72 → ¬ 3 ∣ n.val → n.val ∣ 8)
      ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 72) hd)⟩ hd hi
  have hn := P.card_dvd_index.trans hu
  have hcases : Nat.card (Sylow 3 H) = 1 ∨ Nat.card (Sylow 3 H) = 4 :=
    (by decide : ∀ n : Fin 9, n.val ∣ 8 → n.val ≡ 1 [MOD 3] → n.val = 1 ∨ n.val = 4)
      ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) hn)⟩ hn (card_sylow_modEq_one _ _)
  rcases hcases with h|h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    have : S.Normal := Sylow.normal_of_subsingleton P
    have : Group.IsNilpotent S := P.isPGroup.isNilpotent
    have he := six_no_solvable_normal hc ht S inferInstance
    rw [he,Subgroup.index_bot] at hi
    omega
  let N := Subgroup.normalizer (S : Set H)
  have he : N.index = 4 := P.card_eq_index_normalizer.symm.trans h
  have ha := N.card_mul_index
  rw [he] at ha
  have hl := six_index hc ht N (by omega)
  rw [he,show Nat.factorial 4 = 24 by decide] at hl
  omega

theorem six_top_order [DecidableEq I] (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (ha : ¬ alternatingGroup I ≤ H) : Nat.card H = 60 ∨ Nat.card H = 120 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hd := H.card_subgroup_dvd_card
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=I),hc,show Nat.factorial 6 = 720 by decide] at hd
  have hu := six_nongiant_bound hc ha
  have h6 := (stabilizer H (Classical.arbitrary I)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α:=I),hc] at h6
  have h4 := six_four_dvd hc ht
  have hl : Nat.card H = 12 ∨ Nat.card H = 24 ∨ Nat.card H = 48 ∨ Nat.card H = 36 ∨
      Nat.card H = 72 ∨ Nat.card H = 60 ∨ Nat.card H = 120 :=
    (by decide : ∀ k : Fin 121, k.val ∣ 720 → 6 ∣ k.val → 4 ∣ k.val →
      k.val = 12 ∨ k.val = 24 ∨ k.val = 48 ∨ k.val = 36 ∨ k.val = 72 ∨ k.val = 60 ∨ k.val = 120)
      ⟨_,Nat.lt_succ_of_le hu⟩ hd h6 h4
  by_contra h
  have := six_two_cases hc ht
  have := six_three_cases hc ht
  tauto

end Lieb.Reduction
