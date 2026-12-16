module
public import LiebMasterReductionLean.RigidPartner

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

theorem double_prime_not_regular [DecidableEq I] (ht : IsPreprimitive H I) (hp : p.Prime)
    (h5 : 5 ≤ p) (hn : Nat.card I = 2*p) {N : Subgroup H} [N.Normal]
    (h : ∀ i : I, Function.Bijective fun x : N => x.val.val i) : False := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have : Fact p.Prime := ⟨hp⟩
  let i := Classical.arbitrary I
  have hc := Nat.card_congr (Equiv.ofBijective _ (h i))
  have he : Nat.card N = 2*p := hc.trans hn
  let s := Perm.sign.comp H.subtype
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p (show p ∣ Nat.card N by rw [he]; exact dvd_mul_left _ _)
  have hs : s y.val = 1 := by
    have hy' : y.val^p = 1 := congrArg Subtype.val (show y^p = 1 by rw [← hy,pow_orderOf_eq_one])
    have hh := congrArg s hy'
    rw [map_pow,map_one] at hh
    rcases Int.units_eq_one_or (s y.val) with hv|hv
    · exact hv
    rw [hv,(hp.odd_of_ne_two (by omega)).neg_one_pow] at hh
    contradiction
  let K := N ⊓ s.ker
  have hk : K ≠ ⊥ := by
    intro hh
    have hy1 : y.val ∈ K := ⟨y.property,MonoidHom.mem_ker.mpr hs⟩
    rw [hh,Subgroup.mem_bot] at hy1
    rw [show y = 1 from Subtype.ext hy1,orderOf_one] at hy
    omega
  have := transitive_normal (H:=H) inferInstance K hk
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 (show 2 ∣ Nat.card N by omega)
  obtain ⟨z,hz⟩ := exists_smul_eq K i (x.val.val i)
  have hz' : (⟨z.val,z.property.1⟩ : N) = x := (h i).1 hz
  have hsign : Perm.sign x.val.val = 1 := by
    rw [← hz']
    exact MonoidHom.mem_ker.mp z.property.2
  have hfix : IsEmpty (Function.fixedPoints x.val.val) := by
    constructor
    rintro ⟨j,hj⟩
    have hx1 : x = 1 := (h j).1 hj
    rw [hx1,orderOf_one] at hx
    contradiction
  have hx2 : x.val.val ^ 2 = 1 := congrArg (fun u : N => u.val.val)
    (show x^2 = 1 by rw [← hx,pow_orderOf_eq_one])
  rw [Perm.sign_of_pow_two_eq_one hx2,Fintype.card_eq_zero (α:=↥(Function.fixedPoints x.val.val)),← Nat.card_eq_fintype_card,hn,
    Nat.sub_zero,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    (hp.odd_of_ne_two (by omega)).neg_one_pow] at hsign
  contradiction

theorem double_prime_quotient {Q : Type} [Group Q] [Finite Q] (ht : IsPreprimitive H I)
    (hp : p.Prime) (h5 : 5 ≤ p) (hn : Nat.card I = 2*p)
    (f : H →* Q) (hs : Function.Surjective f) (hq : ¬ IsCyclic Q)
    (hd : p ∣ Nat.card Q) : Function.Injective f := by
  by_contra hf
  have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hf)
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have : Fact p.Prime := ⟨hp⟩
  apply double_prime_not_regular (N:=f.ker) ht hp h5 hn
  apply free_normal hk
  intro i x hx hi
  have hq' : Function.Surjective (f.comp (stabilizer H i).subtype) := by
    intro y
    obtain ⟨u,rfl⟩ := hs y
    obtain ⟨k,hk'⟩ := exists_smul_eq f.ker (u • i) i
    have he : k.val * u ∈ stabilizer H i := mem_stabilizer_iff.mpr (by rw [mul_smul]; exact hk')
    refine ⟨⟨_,he⟩,?_⟩
    change f (k.val * u) = f u
    rw [map_mul,MonoidHom.mem_ker.mp k.property,one_mul]
  have hd' : p ∣ Nat.card (stabilizer H i) := by
    rw [← Subgroup.card_ker_mul_card_of_surjective hq']
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd'
  have ho : orderOf g.val.val = p := (orderOf_injective H.subtype H.subtype_injective g.val).trans
    ((orderOf_injective (stabilizer H i).subtype (stabilizer H i).subtype_injective g).trans hg)
  have hcy := Perm.isCycle_of_prime_order (σ:=g.val.val) (ho.symm ▸ hp) (by
    rw [ho,← hn,Nat.card_eq_fintype_card,← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,fun h => ?_⟩
    exact Perm.mem_supportFinset_iff.mp (h (Finset.mem_univ i)) (mem_stabilizer_iff.mp g.property))
  have hm := Set.ncard_add_ncard_compl (g.val.val.supportFinset : Set I)
  rw [Set.ncard_coe_finset,← hcy.orderOf,ho] at hm
  have h2 : IsMultiplyPreprimitive H I 2 := by
    apply ht.is_two_preprimitive (s := (g.val.val.supportFinset : Set I)ᶜ)
      (n := p - 1) (by omega) (by omega)
    have := Perm.isPretransitive_of_isCycle_mem hcy g.val.property
    apply IsPreprimitive.of_prime_card
    convert hp using 1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← ho,hcy.orderOf]
    apply congr_arg
    ext y
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  obtain ⟨ht',q,hq'',he⟩ := point_descent h2 hs hk i
  let J := ofStabilizer H i
  let L := toPermHom (stabilizer H i) J
  let a : stabilizer H i := ⟨x,mem_stabilizer_iff.mpr hi⟩
  have hc : Nat.card J = 2*p-1 := by rw [nat_card_ofStabilizer_eq,hn]
  have hin := long_prime_quotient (I:=J) ht' hp (by omega) (by omega) q hq'' hq hd
  have hz : L a = 1 := congrArg Subtype.val (hin ((he a).trans (hx.trans (map_one q).symm)))
  apply Subtype.ext
  apply Perm.ext
  intro j
  by_cases h : j = i
  · subst j; exact hi
  exact congrArg Subtype.val (DFunLike.congr_fun hz (⟨j,h⟩ : J))

end Lieb.Reduction
