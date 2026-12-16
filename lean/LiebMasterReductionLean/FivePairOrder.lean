module

public import LiebMasterReductionLean.FivePairCode
public import LiebMasterReductionLean.AllBlocks

/-! A ten-letter action of order dividing forty has two blocks of five. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction

theorem order_five_top {T : Subgroup (Perm (Fin 5))}
    (ht : ∀ i j, ∃ g : T, g.val i = j) (ha : ¬ alternatingGroup (Fin 5) ≤ T) :
    Nat.card T ∣ 20 := by
  obtain ⟨e,he⟩ := five_transport (Fintype.card_fin 5) ht ha
  let f : T →* LiebSubgroup.F20Subgroup :=
    (e.permCongrHom.toMonoidHom.comp T.subtype).codRestrict _ he
  have hf : Function.Injective f := fun x y h => Subtype.ext
    (e.permCongr.injective (congrArg Subtype.val h))
  have hcard : Nat.card LiebSubgroup.F20Subgroup = 20 := by
    let v : LiebSubgroup.F20Subgroup ≃ ↥LiebSubgroup.L_F20_all.toFinset :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun σ => (LiebSubgroup.F20_mem_iff σ).trans
        List.mem_toFinset.symm)
    rw [Nat.card_congr v,Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  exact hcard ▸ Subgroup.card_dvd_of_injective f hf

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

omit [DecidableEq I] in
theorem ten_block [IsPretransitive H I] (hc : Fintype.card I = 10)
    (hd : Nat.card H ∣ 40) :
    ∃ B : Set I, IsBlock H B ∧ ¬ IsTrivialBlock B ∧ (orbit H B).ncard = 2 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 H := Classical.arbitrary _
  let S : Subgroup H := P
  have hten := (stabilizer H (Classical.arbitrary I)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_eq_fintype_card (α:=I),hc] at hten
  have hi : ¬ 5 ∣ S.index := P.not_dvd_index
  have hs : 5 ∣ Nat.card S := by
    have h5 : 5 ∣ Nat.card H := dvd_trans (by decide : 5 ∣ 10) hten
    rw [← S.card_mul_index] at h5
    exact (Nat.prime_five.dvd_mul.mp h5).resolve_right hi
  obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
  change Nat.card S = 5 ^ k at hk
  have hS : Nat.card S = 5 := by
    have hu := S.card_subgroup_dvd_card.trans hd
    by_cases h : 2 ≤ k
    · have hh := (pow_dvd_pow 5 h).trans (hk ▸ hu : 5^k ∣ 40)
      exact False.elim ((by decide : ¬ 5^2 ∣ 40) hh)
    have h1 : k = 1 := by
      have h0 : k ≠ 0 := by intro he; rw [hk,he,pow_zero] at hs; contradiction
      omega
    rw [hk,h1,pow_one]
  have h8 : S.index ∣ 8 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
    rw [← hS,S.card_mul_index,hS]
    exact hd
  have hn := P.card_dvd_index.trans h8
  have hn1 : Nat.card (Sylow 5 H) = 1 :=
    (by decide : ∀ n : Fin 9, n.val ∣ 8 → n.val ≡ 1 [MOD 5] → n.val = 1)
      ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) hn)⟩ hn (card_sylow_modEq_one _ _)
  have := (Nat.card_eq_one_iff_unique.mp hn1).1
  have : S.Normal := Sylow.normal_of_subsingleton P
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (1 : S)
  obtain ⟨i,hi⟩ : ∃ i : I, x.val.val i ≠ i := by
    by_contra! h
    exact hx (Subtype.ext (Subtype.ext (Perm.ext h)))
  have hB : IsBlock H (orbit S i) := IsBlock.orbit_of_normal _
  have he : (orbit S i).ncard = 5 := by
    have h := (stabilizer S i).index_dvd_card
    rw [index_stabilizer,hS] at h
    apply (Nat.dvd_prime Nat.prime_five).mp h |>.resolve_left
    have ht := Set.one_lt_ncard_iff_nontrivial.mpr
      (show (orbit S i).Nontrivial from ⟨_,mem_orbit i x,_,mem_orbit_self i,hi⟩)
    omega
  have hm := hB.ncard_block_mul_ncard_orbit_eq ⟨i,mem_orbit_self i⟩
  rw [he,Nat.card_eq_fintype_card,hc] at hm
  refine ⟨_,hB,?_,by omega⟩
  rintro (h|h)
  · exact hi (h (mem_orbit i x) (mem_orbit_self i))
  rw [h,Set.ncard_univ,Nat.card_eq_fintype_card,hc] at he
  contradiction

theorem Minimal.no_ten_small (h : Minimal H) (i : I)
    (hc : Fintype.card (orbit H i) = 10) (hd : Nat.card H ∣ 40) : False := by
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  have hdiv : Nat.card (orbitAction H i).range ∣ Nat.card H :=
    ⟨_,(Subgroup.card_ker_mul_card_range (orbitAction H i)).symm.trans (mul_comm _ _)⟩
  obtain ⟨B,hB,hnt,hb⟩ := ten_block hc (hdiv.trans hd)
  have hh := (h.all_blocks i B hB hnt).1
  omega

end Lieb.Reduction
