module
public import LiebMasterReductionLean.PointDescent

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {Q : Type} [Group Q] {f : H →* Q}

/-- A nontrivial kernel fixing one point admits an involution fixing that point,
since its action on the other p+1 letters is transitive. -/
theorem fixed_involution (ht : IsPreprimitive H I) (hp : p.Prime)
    (hn : Nat.card I = p+2) (hu : Nat.card I < 2*p)
    (hs : Function.Surjective f) (hd : p ∣ Nat.card Q) (hf : ¬ Function.Injective f) :
    ∃ i : I, ∃ x : H, f x = 1 ∧ x.val i = i ∧ x*x = 1 ∧ x ≠ 1 := by
  have : Finite Q := Finite.of_surjective f hs
  have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hf)
  have dv : p ∣ Nat.card H := by rw [← Subgroup.card_ker_mul_card_of_surjective hs]; exact dvd_mul_of_dvd_right hd _
  have hm := long_prime_step ht hp (by omega) hu dv
  have hnfree : ¬ ∀ i : I, ∀ x : H, f x = 1 → x.val i = i → x = 1 :=
    fun he => long_prime_not_regular hp hn.ge hu dv (free_normal hk he)
  push Not at hnfree
  obtain ⟨i,x,hx,hxi,hne⟩ := hnfree
  obtain ⟨ht',q,hq,he⟩ := point_descent hm hs hk i
  let S := stabilizer H i
  let J := ofStabilizer H i
  let L := toPermHom S J
  let a : S := ⟨x,mem_stabilizer_iff.mpr hxi⟩
  have hin : Function.Injective L.rangeRestrict := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro j
    by_cases hj : j = i
    · subst j
      exact (mem_stabilizer_iff.mp u.property).trans (mem_stabilizer_iff.mp v.property).symm
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val h) (⟨j,hj⟩ : J))
  have hne' : q.ker ≠ ⊥ := by
    intro h
    exact hne (congrArg Subtype.val (show a = 1 from hin
      ((q.ker_eq_bot_iff.mp h ((he a).trans (hx.trans (map_one q).symm))).trans
        (map_one L.rangeRestrict).symm)))
  have := transitive_normal (H:=L.range) inferInstance q.ker hne'
  have hc : Nat.card J = p+1 := by rw [nat_card_ofStabilizer_eq,hn]; omega
  have : Nonempty J := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card J)).1
  have dd := (stabilizer q.ker (Classical.arbitrary J)).index_dvd_card
  rw [index_stabilizer_of_transitive,hc] at dd
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' 2 ((show 2 ∣ p+1 by obtain ⟨k,hk'⟩ := hodd; omega).trans dd)
  obtain ⟨u,hu'⟩ := L.rangeRestrict_surjective y.val
  have ho : orderOf u.val = 2 := by
    exact (orderOf_injective S.subtype S.subtype_injective u).trans
      ((orderOf_injective L.rangeRestrict hin u).symm.trans ((congrArg orderOf hu').trans
        ((orderOf_injective q.ker.subtype q.ker.subtype_injective y).trans hy)))
  exact ⟨i,u.val,(he u).symm.trans (hu'.symm ▸ MonoidHom.mem_ker.mp y.property),
    mem_stabilizer_iff.mp u.property,by rw [← sq,← ho,pow_orderOf_eq_one],
    fun h => by rw [h,orderOf_one] at ho; contradiction⟩

theorem two_points_free (ht : IsPreprimitive H I) (hp : p.Prime)
    (hn : Nat.card I = p+2) (hu : Nat.card I < 2*p)
    (hs : Function.Surjective f) (hq : ¬ IsCyclic Q)
    (hd : p ∣ Nat.card Q) (hk : IsPretransitive f.ker I)
    {i j : I} (hij : j ≠ i) (x : H) (hx : f x = 1)
    (hi : x.val i = i) (hj : x.val j = j) : x = 1 := by
  have : Finite Q := Finite.of_surjective f hs
  have hm := long_prime_step ht hp (by omega) hu
    (by rw [← Subgroup.card_ker_mul_card_of_surjective hs]; exact dvd_mul_of_dvd_right hd _)
  obtain ⟨ht',q,hs',he⟩ := point_descent hm hs hk i
  let J := ofStabilizer H i
  let L := toPermHom (stabilizer H i) J
  let a : stabilizer H i := ⟨x,mem_stabilizer_iff.mpr hi⟩
  have hc : Nat.card J = p+1 := by rw [nat_card_ofStabilizer_eq,hn]; omega
  have hz : L a = 1 := congrArg Subtype.val (prime_successor_free ht' hp hc hs' hq hd
    (⟨j,hij⟩ : J) (L.rangeRestrict a) ((he a).trans hx) (Subtype.ext hj))
  apply Subtype.ext
  apply Perm.ext
  intro k
  by_cases h : k = i
  · subst k; exact hi
  exact congrArg Subtype.val (DFunLike.congr_fun hz (⟨k,h⟩ : J))

end Lieb.Reduction
