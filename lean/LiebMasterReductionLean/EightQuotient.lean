module

public import LiebMasterReductionLean.PrimeCompanion
public import Mathlib.GroupTheory.GroupAction.Jordan

/-! A primitive group of degree eight with a factor of order five is
doubly transitive. Every proper noncyclic quotient is then also a
quotient of a point stabilizer in its prime-degree action. -/
@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction

variable {I : Type} [Fintype I] {H : Subgroup (Perm I)}

theorem eight_double (hc : Fintype.card I = 8) (ht : IsPreprimitive H I)
    (hd : 5 ∣ Nat.card H) : IsMultiplyPretransitive H I 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have he : orderOf g.val = 5 := (orderOf_injective H.subtype H.subtype_injective g).trans hg
  have hcy := Perm.isCycle_of_prime_order' (σ := g.val) (by rw [he]; decide) (by omega)
  have hm : Set.ncard ((g.val.supportFinset : Set I)ᶜ) = 2 + 1 := by
    have := Set.ncard_add_ncard_compl (g.val.supportFinset : Set I)
    rw [Set.ncard_coe_finset,← hcy.orderOf,he,Nat.card_eq_fintype_card,hc] at this
    omega
  apply ht.is_two_pretransitive hm (by rw [Nat.card_eq_fintype_card,hc]; decide)
  exact Perm.isPretransitive_of_isCycle_mem hcy g.property

theorem point_prime_quotient {Q : Type} [Group Q] [Finite Q] (i : I)
    (hp : (Nat.card I - 1).Prime) (ht : IsMultiplyPretransitive H I 2)
    (f : H →* Q) (hs : Function.Surjective f) (hn : ¬ IsCyclic Q)
    (hk : IsPretransitive f.ker I) : Nat.card I - 1 ∣ Nat.card Q := by
  have : IsPretransitive H I := ⟨fun x y => by
    obtain ⟨g,hg⟩ := exists_smul_eq f.ker x y
    exact ⟨g.val,hg⟩⟩
  let S := stabilizer H i
  let J := ofStabilizer H i
  let L := toPermHom S J
  have hL : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro j
    by_cases hj : j = i
    · subst j
      exact (mem_stabilizer_iff.mp x.property).trans (mem_stabilizer_iff.mp y.property).symm
    exact congrArg Subtype.val (DFunLike.congr_fun he (⟨j,hj⟩ : J))
  have htr : IsPretransitive (stabilizer H i) (ofStabilizer H i) := by
    rw [← is_one_pretransitive_iff]
    rwa [← ofStabilizer.isMultiplyPretransitive]
  have : IsPretransitive L.range J := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq (stabilizer H i) x y
    exact ⟨L.rangeRestrict g,hg⟩
  have hjs : Nat.card J = Nat.card I - 1 := nat_card_ofStabilizer_eq H i
  have hj : (Nat.card J).Prime := by rwa [hjs]
  have hv : Function.Surjective (f.comp S.subtype) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨k,hk'⟩ := exists_smul_eq f.ker (x • i) i
    have hx : k.val * x ∈ S := mem_stabilizer_iff.mpr (by rw [mul_smul]; exact hk')
    refine ⟨⟨_,hx⟩,?_⟩
    change f (k.val * x) = f x
    rw [map_mul,MonoidHom.mem_ker.mp k.property,one_mul]
  let e := MonoidHom.ofInjective hL
  let q := (f.comp S.subtype).comp e.symm.toMonoidHom
  have hq : Function.Surjective q := hv.comp e.symm.surjective
  have hi := prime_quotient_injective hj q hq hn
  have : Nonempty J := (Nat.card_pos_iff.mp hj.pos).1
  have hd := (stabilizer L.range (Classical.arbitrary J)).index_dvd_card
  rw [index_stabilizer_of_transitive,hjs,Nat.card_congr (Equiv.ofBijective q ⟨hi,hq⟩)] at hd
  exact hd

theorem eight_quotient {Q : Type} [Group Q] [Finite Q] (hc : Fintype.card I = 8)
    (ht : IsPreprimitive H I) (f : H →* Q) (hs : Function.Surjective f)
    (hn : ¬ IsCyclic Q) (hd : 5 ∣ Nat.card Q) (h7 : ¬ 7 ∣ Nat.card Q) : Function.Injective f := by
  by_contra hi
  have hu : 5 ∣ Nat.card H := by
    rw [← Subgroup.card_ker_mul_card_of_surjective hs]
    exact dvd_mul_of_dvd_right hd _
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hk := transitive_normal (H := H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hi)
  have hl := point_prime_quotient (Classical.arbitrary I)
    (by rw [Nat.card_eq_fintype_card,hc]; decide) (eight_double hc ht hu) f hs hn hk
  rw [Nat.card_eq_fintype_card,hc] at hl
  exact h7 hl

end Lieb.Reduction
