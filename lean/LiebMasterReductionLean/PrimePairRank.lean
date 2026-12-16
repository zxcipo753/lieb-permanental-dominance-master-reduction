module
public import LiebMasterReductionLean.PrimeCode

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {b : ℕ}

open PairTransport SignCode

theorem even_part_bound (K : Subgroup (Bits b)) :
    Nat.card K ≤ Nat.card (K ⊓ (parityMap b).ker : Subgroup (Bits b)) * 2 := by
  let f := (parityMap b).comp K.subtype
  let L := K ⊓ (parityMap b).ker
  let r : f.ker → L := fun x => ⟨x.val.val,x.val.property,x.property⟩
  have hr := Nat.card_le_card_of_injective r (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → Bits b) h)))
  have hs := Nat.card_le_card_of_injective _ f.range.subtype_injective
  rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at hs
  exact (Subgroup.card_ker_mul_card_range f).symm.le.trans (Nat.mul_le_mul hr hs)

variable [DecidableEq I] {i : I} {u : orbit H i ≃ Fin b × Fin 2} {p : H →* Perm (Fin b)}

/-- The number of independent even flips is strictly below b-1 but within one
of half the degree or larger. The congruence is forced by a prime cycle on pairs. -/
theorem Minimal.prime_pair_code (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y) (hb : 5 ≤ b) (hpr : b.Prime)
    (hp : ∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) :
    ∃ d : ℕ, b < 2*(d+1) ∧ d < b-1 ∧ 2^d ≡ 1 [MOD b] ∧
      2^b < Nat.card p.ker ^ 2 ∧ Nat.card p.ker ≤ 2^(d+1) := by
  have : NeZero b := ⟨by omega⟩
  have ht' := blocks_transitive hp
  have : IsPretransitive p.range (Fin b) := ⟨fun j k => by
    obtain ⟨g,hg⟩ := ht' j k
    exact ⟨p.rangeRestrict g,hg⟩⟩
  have hprim : IsPreprimitive p.range (Fin b) := IsPreprimitive.of_prime_card (by rwa [Nat.card_fin])
  have hl := h.pair_kernel_bound (by omega) hp hprim (h.pair_nongiant hs ht hb hp)
  obtain ⟨s,hsg,hinj,_,he⟩ := h.pair_obstruction hs hb hp
  rw [outside_trivial ht] at he
  let K := code p s hsg ⊤
  let L := K ⊓ (parityMap b).ker
  have hf : Nat.card p.ker ≤ Nat.card K := by
    let f : p.ker → K := fun x => ⟨s x.val,x.val,Subgroup.mem_top _,MonoidHom.mem_ker.mp x.property,rfl⟩
    apply Nat.card_le_card_of_injective f
    intro x y hxy
    have ho := hinj x.val y.val ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm) (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply Subtype.ext
    exact Perm.ext fun j => congrArg Subtype.val
      (DFunLike.congr_fun ho (⟨j,mem_orbit_iff.mpr (ht i j)⟩ : orbit H i))
  have hd : Nat.card L ∣ 2^(b-1) := by
    rw [← parity_order]
    exact Subgroup.card_dvd_of_le inf_le_right
  obtain ⟨d,hd,hd'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hu : Nat.card p.ker ≤ 2^(d+1) := by
    rw [pow_succ,← hd']
    exact hf.trans (even_part_bound K)
  have hh := hl.trans_le (Nat.pow_le_pow_left hu 2)
  rw [← pow_mul] at hh
  have hm : Nat.card L ≡ 1 [MOD b] := even_code_mod hpr hb hsg ht'
  rw [hd'] at hm
  refine ⟨d,?_,?_,hm,hl,hu⟩
  · rw [mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  apply lt_of_le_of_ne hd
  intro eq
  have hL : L = (parityMap b).ker := Subgroup.eq_of_le_of_card_ge inf_le_right
    (by rw [hd',eq,parity_order])
  apply he
  intro v hv
  exact (show L ≤ K from inf_le_left) (hL.symm ▸
    (show v ∈ (parityMap b).ker from MonoidHom.mem_ker.mpr hv))

end Lieb.Reduction
