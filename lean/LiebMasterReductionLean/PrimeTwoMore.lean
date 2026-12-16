module
public import LiebMasterReductionLean.TwoPoints

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {Q : Type} [Group Q] {f : H →* Q}

theorem long_prime_move (ht : IsPreprimitive H I) (hp : p.Prime)
    (hn : Nat.card I = p+2) (hu : Nat.card I < 2*p)
    (hs : Function.Surjective f) (hd : p ∣ Nat.card Q) (hk : IsPretransitive f.ker I)
    {i j k : I} (hi : i ≠ j) (hj : k ≠ j) (hk' : i ≠ k) :
    ∃ u : H, u.val j = j ∧ u.val k = k ∧ u.val i ≠ i := by
  have : Finite Q := Finite.of_surjective f hs
  have hm := long_prime_step ht hp (by omega) hu
    (by rw [← Subgroup.card_ker_mul_card_of_surjective hs]; exact dvd_mul_of_dvd_right hd _)
  obtain ⟨ht',q,hs',_⟩ := point_descent hm hs hk j
  let J := ofStabilizer H j
  let L := toPermHom (stabilizer H j) J
  have hc : Nat.card J = p+1 := by rw [nat_card_ofStabilizer_eq,hn]; omega
  have := long_prime_step (I:=J) ht' hp (by omega) (by omega)
    (by rw [← Subgroup.card_ker_mul_card_of_surjective hs']; exact dvd_mul_of_dvd_right hd _)
  let a : J := ⟨k,hj⟩
  let D := ofStabilizer L.range a
  let b : D := ⟨⟨i,hi⟩,show (⟨i,hi⟩ : J) ≠ a from fun h => hk' (congrArg Subtype.val h)⟩
  have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [nat_card_ofStabilizer_eq,hc]; omega)
  have : IsPretransitive (stabilizer L.range a) D := by
    rw [← is_one_pretransitive_iff,← ofStabilizer.isMultiplyPretransitive]
    exact IsMultiplyPreprimitive.isMultiplyPretransitive ..
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨g,hg⟩ := exists_smul_eq (stabilizer L.range a) b c
  obtain ⟨u,he⟩ := L.rangeRestrict_surjective g.val
  refine ⟨u.val,mem_stabilizer_iff.mp u.property,?_,?_⟩
  · have h : L.rangeRestrict u • a = a := he.symm ▸ mem_stabilizer_iff.mp g.property
    exact congrArg Subtype.val h
  intro h
  apply hc'
  rw [← hg]
  apply Subtype.ext
  change g.val • b.val = b.val
  rw [← he]
  exact Subtype.ext h

/-- The kernel cannot contain the unique involution interchanging a chosen pair.
Conjugation by a two-point stabilizer would move its sole fixed point. -/
theorem prime_two_more (ht : IsPreprimitive H I) (hp : p.Prime)
    (hn : Nat.card I = p+2) (hu : Nat.card I < 2*p)
    (hs : Function.Surjective f) (hq : ¬ IsCyclic Q) (hd : p ∣ Nat.card Q) :
    Function.Injective f := by
  by_contra hf
  have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hf)
  obtain ⟨i,x,hx,hxi,hsq,hne⟩ := fixed_involution ht hp hn hu hs hd hf
  obtain ⟨j,hj⟩ : ∃ j, x.val j ≠ j := by
    by_contra! he
    exact hne (Subtype.ext (Perm.ext he))
  have hij : i ≠ j := fun h => hj (h ▸ hxi)
  have hik : i ≠ x.val j := fun h => hij (x.val.injective (hxi.trans h))
  obtain ⟨u,uj,uk,ui⟩ := long_prime_move ht hp hn hu hs hd hk hij hj hik
  have hs' (a : I) : x.val (x.val a) = a :=
    DFunLike.congr_fun (congrArg Subtype.val hsq) a
  have hc : x * u * x * u⁻¹ = 1 := by
    apply two_points_free ht hp hn hu hs hq hd hk hj
    · rw [map_mul,map_mul,map_mul,map_inv,hx,one_mul,mul_one,mul_inv_cancel]
    · change x.val (u.val (x.val (u.val⁻¹ j))) = j
      rw [show u.val⁻¹ j = j from u.val.symm_apply_eq.mpr uj.symm,uk,hs']
    change x.val (u.val (x.val (u.val⁻¹ (x.val j)))) = x.val j
    rw [show u.val⁻¹ (x.val j) = x.val j from u.val.symm_apply_eq.mpr uk.symm,hs',uj]
  have hfix : x.val (u.val i) = u.val i := by
    have e : x * u * x = u := mul_inv_eq_one.mp hc
    have he : x.val (u.val (x.val i)) = u.val i := DFunLike.congr_fun (congrArg Subtype.val e) i
    rwa [hxi] at he
  exact hne (two_points_free ht hp hn hu hs hq hd hk ui x hx hxi hfix)

end Lieb.Reduction
