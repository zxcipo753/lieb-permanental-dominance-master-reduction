module

public import LiebMasterReductionLean.SixActions
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow

/-!
# The normal subgroups of a primitive six-letter action

A subgroup of index at most four with solvable core gives a solvable
group. Apply this to a Sylow 3-subgroup for the small possible orders.
-/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

theorem solvable_small_six {G : Type} [Group G] [Finite G]
    (hd : 6 ∣ Nat.card G) (hl : Nat.card G ≤ 20) : Group.IsSolvable G := by
  let P : Sylow 3 G := Classical.arbitrary _
  let S : Subgroup G := P
  have hp : Group.IsNilpotent S := P.isPGroup.isNilpotent
  have hu : S.index ≤ 4 := by
    have hn : ¬ 3 ∣ S.index := P.not_dvd_index
    have he := S.index_dvd_card
    have hpos := Nat.card_pos (α := G)
    have hw : Nat.card G = 6 ∨ Nat.card G = 12 ∨ Nat.card G = 18 := by omega
    have : S.index ∣ 36 := he.trans (by rcases hw with h|h|h <;> rw [h] <;> decide)
    have hh := Nat.le_of_dvd hpos he
    exact (by decide : ∀ k : Fin 21, ¬ 3 ∣ k.val → k.val ∣ 36 → k.val ≤ 4)
      ⟨S.index,by omega⟩ hn this
  have : Group.IsSolvable (Perm (G ⧸ S)) := Perm.isSolvable hu
  refine Group.isSolvable_of_ker_le_range S.subtype (toPermHom G (G ⧸ S)) ?_
  rw [← Subgroup.normalCore_eq_ker, Subgroup.range_subtype]
  exact S.normalCore_le

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

omit [DecidableEq I] in
theorem six_no_solvable_normal (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (N : Subgroup H) [N.Normal] (hs : Group.IsSolvable N) : N = ⊥ := by
  obtain ⟨m,hm⟩ := hs.solvable
  induction m with
  | zero =>
    apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (show (⟨x,hx⟩ : N) = 1 from
      Subgroup.mem_bot.mp (hm ▸ (Subgroup.mem_top (⟨x,hx⟩ : N)))))
  | succ m ih =>
    apply ih
    let D := Subgroup.derivedSeries N m
    have ha : IsMulCommutative D := Subgroup.commutator_self_eq_bot_iff.mp hm
    have hv : IsMulCommutative (D.map N.subtype) := by
      apply isMulCommutative_iff.mpr
      rintro ⟨_,a,ha',rfl⟩ ⟨_,b,hb',rfl⟩
      have he : a * b = b * a := congrArg Subtype.val (isMulCommutative_iff.mp ha ⟨a,ha'⟩ ⟨b,hb'⟩)
      exact Subtype.ext (congrArg N.subtype he)
    have he := six_primitive_radical hc ht _ hv
    exact bot_unique (fun x hx => Subgroup.mem_bot.mpr (Subtype.ext
      (Subgroup.mem_bot.mp (he ▸ Subgroup.mem_map_of_mem N.subtype (show x ∈ D from hx)))))

omit [DecidableEq I] in
theorem six_normal_large (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (N : Subgroup H) [N.Normal] (hn : N ≠ ⊥) : 20 < Nat.card N := by
  by_contra! hl
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have := transitive_normal (H := H) inferInstance N hn
  let i := Classical.arbitrary I
  have hd := (stabilizer N i).index_dvd_card
  rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card (α := I),hc] at hd
  exact hn (six_no_solvable_normal hc ht N (solvable_small_six hd hl))

theorem six_nongiant_bound (hc : Fintype.card I = 6) (ha : ¬ alternatingGroup I ≤ H) :
    Nat.card H ≤ 120 := by
  have he : H.normalCore = ⊥ := by
    by_contra hn
    have hi : 5 ≤ Nat.card I := by rw [Nat.card_eq_fintype_card,hc]; decide
    exact ha ((Perm.alternatingGroup_le_of_normal hi
      ((Subgroup.nontrivial_iff_ne_bot _).mpr hn)).trans H.normalCore_le)
  have h := H.index_normalCore_le_factorial_index
  rw [he,Subgroup.index_bot,Nat.card_perm,Nat.card_eq_fintype_card,hc] at h
  have hi : 6 ≤ H.index := by
    by_contra! hn
    have hh := Nat.factorial_le (show H.index ≤ 5 by omega)
    exact (by decide : ¬ Nat.factorial 6 ≤ Nat.factorial 5) (h.trans hh)
  have hm := H.card_mul_index
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := I),hc,show Nat.factorial 6 = 720 by decide] at hm
  have := Nat.mul_le_mul_left (Nat.card H) hi
  omega

end Lieb.Reduction
