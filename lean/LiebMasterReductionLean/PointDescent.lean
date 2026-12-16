module
public import LiebMasterReductionLean.LongCycle

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {Q : Type} [Group Q] {f : H →* Q}

omit [Fintype I] in
/-- Realize a quotient on the remaining letters after one point is fixed.
The homomorphism on the new permutation image records exactly the old values. -/
theorem point_descent (ht : IsMultiplyPreprimitive H I 2) (hs : Function.Surjective f)
    (hk : IsPretransitive f.ker I) (i : I) :
    let S := stabilizer H i
    let J := ofStabilizer H i
    let L := toPermHom S J
    IsPreprimitive L.range J ∧ ∃ q : L.range →* Q, Function.Surjective q ∧
      ∀ x : S, q (L.rangeRestrict x) = f x.val := by
  let S := stabilizer H i
  let J := ofStabilizer H i
  let L := toPermHom S J
  have : IsPretransitive H I := ⟨fun x y => by
    obtain ⟨g,hg⟩ := exists_smul_eq f.ker x y
    exact ⟨g.val,hg⟩⟩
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
  refine ⟨?_,q,hv.comp e.symm.surjective,fun x => ?_⟩
  · let r : J →ₑ[L.rangeRestrict] J := ⟨id,fun _ _ => rfl⟩
    apply (isPreprimitive_congr (f := r) L.rangeRestrict_surjective Function.bijective_id).mp
    rw [← is_one_preprimitive_iff]
    exact isMultiplyPreprimitive_ofStabilizer H I
  change f (e.symm (e x)).val = _
  rw [e.symm_apply_apply]

omit [Fintype I] in
theorem free_normal (hk : IsPretransitive f.ker I)
    (he : ∀ i : I, ∀ x : H, f x = 1 → x.val i = i → x = 1) (i : I) :
    Function.Bijective fun x : f.ker => x.val.val i := by
  refine ⟨fun x y h => Subtype.ext (inv_mul_eq_one.mp ?_).symm,fun j => exists_smul_eq f.ker i j⟩
  apply he i _ (MonoidHom.mem_ker.mp (f.ker.mul_mem (f.ker.inv_mem y.property) x.property))
  change y.val.val⁻¹ (x.val.val i) = i
  rw [show x.val.val i = y.val.val i from h]
  exact y.val.val.symm_apply_apply _

theorem prime_successor_free (ht : IsPreprimitive H I) (hp : p.Prime)
    (hn : Nat.card I = p+1) (hs : Function.Surjective f) (hq : ¬ IsCyclic Q)
    (hd : p ∣ Nat.card Q) (i : I) (x : H) (hx : f x = 1) (hi : x.val i = i) : x = 1 := by
  have : Finite Q := Finite.of_surjective f hs
  by_cases hu : Function.Injective f
  · exact hu (hx.trans (map_one f).symm)
  have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hu)
  have hm := long_prime_step ht hp (by omega) (by have := hp.two_le; omega)
    (by rw [← Subgroup.card_ker_mul_card_of_surjective hs]; exact dvd_mul_of_dvd_right hd _)
  obtain ⟨ht',q,hq',he⟩ := point_descent hm hs hk i
  let J := ofStabilizer H i
  let L := toPermHom (stabilizer H i) J
  have hj : (Nat.card J).Prime := by rw [nat_card_ofStabilizer_eq,hn]; exact hp
  have hq₀ := prime_quotient_injective hj q hq' hq
  let a : stabilizer H i := ⟨x,mem_stabilizer_iff.mpr hi⟩
  have hz : L a = 1 := congrArg Subtype.val (hq₀ ((he a).trans (hx.trans (map_one q).symm)))
  apply Subtype.ext
  apply Perm.ext
  intro j
  by_cases h : j = i
  · subst j; exact hi
  exact congrArg Subtype.val (DFunLike.congr_fun hz (⟨j,h⟩ : J))

end Lieb.Reduction
