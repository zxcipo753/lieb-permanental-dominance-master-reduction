module
public import LiebMasterReductionLean.PrimePairRank
public import LiebMasterReductionLean.CoupledFifteen

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {b : ℕ}

/-- The alternatives for a transitive imprimitive least failure on twice
a prime number of letters, including the size of the group fixing the pairs. -/
def PrimePairAction (H : Subgroup (Perm I)) (b : ℕ) : Prop :=
  ∃ (u : I ≃ Fin b × Fin 2) (p : H →* Perm (Fin b)),
    (∀ g j, (u (g.val j)).1 = p g (u j).1) ∧
    IsPreprimitive p.range (Fin b) ∧ ¬ alternatingGroup (Fin b) ≤ p.range ∧
    ∃ d k : ℕ, b < 2*k ∧ k ≤ d+1 ∧ d < b-1 ∧ 2^d ≡ 1 [MOD b] ∧ Nat.card p.ker = 2^k

variable [DecidableEq I] [Nonempty I]

theorem Minimal.double_prime_action (h : Minimal H) (hs : SignedBlocks)
    (ht : ∀ x y, ∃ g : H, g.val x = y) (hc : Fintype.card I = 2*b) (hb : 5 ≤ b)
    (hp : b.Prime) (hn : ¬ IsPreprimitive H I) : PrimePairAction H b := by
  let i := Classical.arbitrary I
  have : IsPretransitive H I := ⟨ht⟩
  let e : I →ₑ[(orbitAction H i).rangeRestrict] (orbit H i) :=
    { toFun := fun j => ⟨j,mem_orbit_iff.mpr (ht i j)⟩
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun j => ⟨j.val,rfl⟩⟩
  let v := Equiv.ofBijective e he
  have hc' : Fintype.card (orbit H i) = 2*b :=
    (Fintype.card_congr v).symm.trans hc
  have hnp := mt (isPreprimitive_congr (orbitAction H i).rangeRestrict_surjective he).mpr hn
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨B,hB,hnt⟩ : ∃ B : Set (orbit H i), IsBlock (orbitAction H i).range B ∧
      ¬ IsTrivialBlock B := by
    by_contra! htr
    exact hnp ⟨fun {B} => htr B⟩
  obtain ⟨ha,_,hm⟩ := block_bounds hB hnt
  obtain ⟨htop,hpart⟩ := h.all_blocks i B hB hnt
  rw [hc'] at hm
  have hd := hp.dvd_mul.mp (show b ∣ B.ncard * (orbit (orbitAction H i).range B).ncard by
    rw [hm]; exact dvd_mul_left _ _)
  have hbig : b ≤ (orbit (orbitAction H i).range B).ncard := by
    rcases hd with hd|hd
    · have := Nat.mul_le_mul (Nat.le_of_dvd (by omega) hd) htop
      omega
    exact Nat.le_of_dvd (by omega) hd
  have h₂ : B.ncard = 2 := by
    by_contra! hu
    have := Nat.mul_le_mul (show 3 ≤ B.ncard by omega) hbig
    omega
  rw [h₂] at hm
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm
  rw [h₂,heq] at hpart
  obtain ⟨u,p,hu,_⟩ := hpart
  have : IsPretransitive p.range (Fin b) := ⟨fun x y => by
    obtain ⟨g,hg⟩ := blocks_transitive hu x y
    exact ⟨p.rangeRestrict g,hg⟩⟩
  obtain ⟨d,_,hd,hm',hl,hk⟩ := h.prime_pair_code hs ht hb hp hu
  refine ⟨v.trans u,p,fun g j => hu g (v j),IsPreprimitive.of_prime_card (by rwa [Nat.card_fin]),
    h.pair_nongiant hs ht hb hu,d,?_⟩
  obtain ⟨s,hsg,hinj,_,_⟩ := h.pair_obstruction hs hb hu
  let f : p.ker →* SignCode.Bits b := MonoidHom.mk' (fun g : p.ker => s g.val) (by
    intro x y
    funext j
    change s (x.val*y.val) j = s x.val j * s y.val j
    rw [hsg.mul,MonoidHom.mem_ker.mp y.property,Perm.one_apply])
  have hi : Function.Injective f := by
    intro x y hxy
    have ho := hinj x.val y.val ((MonoidHom.mem_ker.mp x.property).trans
      (MonoidHom.mem_ker.mp y.property).symm) hxy
    exact Subtype.ext (Subtype.ext (Perm.ext fun j => congrArg Subtype.val
      (DFunLike.congr_fun ho (v j))))
  have hdv := Subgroup.card_dvd_of_injective f hi
  rw [SignCode.Bits,Nat.card_fun,Nat.card_eq_fintype_card (α:=ℤˣ),
    Fintype.card_units_int,Nat.card_fin] at hdv
  obtain ⟨k,_,he'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  rw [he',← pow_mul] at hl
  rw [he'] at hk
  exact ⟨k,by rw [mul_comm]; exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hk,hd,hm',he'⟩

end Lieb.Reduction
