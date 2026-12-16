module
public import LiebMasterReductionLean.LongPrimeQuotient
public import LiebMasterReductionLean.SixTopOrder
public import LiebMasterReductionLean.PairPartner

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

/-- Every noncyclic quotient of order at least six is faithful. -/
def RigidImage (G : Type) [Group G] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q), Function.Surjective f →
    ¬ IsCyclic Q → 6 ≤ Nat.card Q → Function.Injective f

theorem giant_rigid (hn : 5 ≤ Nat.card I) (ha : alternatingGroup I ≤ H) : RigidImage H := by
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases giant_dichotomy ha with rfl|rfl
  · have : IsSimpleGroup (alternatingGroup I) := alternatingGroup.isSimpleGroup hn
    intro Q _ _ f hf _ hq
    rw [← f.ker_eq_bot_iff]
    apply (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right
    intro he
    have hh := Subgroup.card_ker_mul_card_of_surjective hf
    rw [he,Subgroup.card_top,mul_eq_left₀ Nat.card_pos.ne'] at hh
    omega
  intro Q _ _ f hf _ hq
  let e := (Subgroup.topEquiv (G := Perm I)).symm
  let q := f.comp e.toMonoidHom
  have hs : Function.Surjective q := hf.comp e.surjective
  suffices Function.Injective q from fun x y he =>
    Subtype.ext (this (a₁:=x.val) (a₂:=y.val) he)
  by_contra hi
  have hl := Perm.alternatingGroup_le_of_normal hn
    ((Subgroup.nontrivial_iff_ne_bot q.ker).mpr (mt q.ker_eq_bot_iff.mp hi))
  have hd := Subgroup.index_dvd_of_le hl
  rw [alternatingGroup.index_eq_two,Subgroup.index_ker,MonoidHom.range_eq_top.mpr hs,
    Subgroup.card_top] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem six_rigid (hc : Fintype.card I = 6) (ht : IsPreprimitive H I) :
    RigidImage H ∧ 5 ∣ Nat.card H ∧ 60 ≤ Nat.card H := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases ha : alternatingGroup I ≤ H
  · have hn : Nat.card I = 6 := Nat.card_eq_fintype_card.trans hc
    refine ⟨giant_rigid (by omega) ha,?_⟩
    rcases giant_dichotomy ha with rfl|rfl
    · rw [nat_card_alternatingGroup,hn]; decide
    rw [Subgroup.card_top,Nat.card_perm,hn]; decide
  have ho := six_top_order hc ht ha
  refine ⟨?_,by omega,by omega⟩
  intro Q _ _ f hf _ hq
  by_contra hi
  have hk := six_normal_large hc ht f.ker (mt f.ker_eq_bot_iff.mp hi)
  have hm := Nat.mul_le_mul hk hq
  rw [Subgroup.card_ker_mul_card_of_surjective hf] at hm
  omega

/-- The exceptional degree p+1 also disappears when the quotient contains
at least half as many elements as the symmetric group on p letters. -/
theorem large_quotient_limit {Q : Type} [Group Q] [Finite Q] (ht : IsPreprimitive H I)
    (hp : p.Prime) (h5 : 5 ≤ p) (f : H →* Q) (hs : Function.Surjective f)
    (hq : ¬ IsCyclic Q) (hd : p ∣ Nat.card Q) (hl : p.factorial ≤ 2 * Nat.card Q)
    (hi : ¬ Function.Injective f) : 2*p ≤ Nat.card I := by
  have hh := Subgroup.card_ker_mul_card_of_surjective hs
  have hu := H.card_subgroup_dvd_card
  rw [Nat.card_perm,← hh] at hu
  have hn := hp.dvd_factorial.mp ((dvd_mul_of_dvd_right hd _).trans hu)
  by_contra! h
  by_cases he : Nat.card I = p
  · exact hi (prime_quotient_injective (he.symm ▸ hp) f hs hq)
  by_cases he' : Nat.card I = p+1
  · have := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hi)
    have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
    have hi' := (stabilizer f.ker (Classical.arbitrary I)).index_dvd_card
    rw [index_stabilizer_of_transitive,he'] at hi'
    have hm := Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos hi') hl
    rw [← Nat.factorial_succ,mul_left_comm,hh,← he'] at hm
    have ha : alternatingGroup I ≤ H := by
      apply Perm.alternatingGroup_le_of_index_le_two
      rw [← Nat.mul_le_mul_right_iff (k:=Nat.card H) Nat.card_pos,H.index_mul_card,Nat.card_perm]
      exact hm
    have hb := (Nat.factorial_le h5).trans hl
    rw [show Nat.factorial 5 = 120 by decide] at hb
    exact hi (giant_rigid (by omega) ha Q f hs hq (by omega))
  exact hi (long_prime_quotient ht hp (by omega) h f hs hq hd)

end Lieb.Reduction
