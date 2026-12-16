module

public import LiebMasterReductionLean.JointComparisons

/-! The even subcode on a prime number of pairs has order congruent to one modulo the prime. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode

variable {b : ℕ}
def parityMap (b : ℕ) : Bits b →* ℤˣ where
  toFun w := ∏ i, w i
  map_one' := by simp
  map_mul' := by intro x y; simp [Finset.prod_mul_distrib]

theorem parity_order [NeZero b] : Nat.card (parityMap b).ker = 2^(b-1) := by
  have h := Subgroup.card_ker_mul_card_of_surjective (f:=parityMap b)
    (show Function.Surjective (parityMap b) from fun y => ⟨bit 0 y,total 0 y⟩)
  rw [Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [h,← pow_succ,Nat.sub_add_cancel (NeZero.pos b)]
  unfold Bits
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_units_int,Nat.card_fin]

theorem prime_transitive (hp : b.Prime) (P : Subgroup (Perm (Fin b))) (hc : Nat.card P = b) :
    IsPretransitive P (Fin b) := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; exact hp.one_lt)
  obtain ⟨x,hx⟩ := exists_ne (1 : P)
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ i := by
    by_contra! h
    exact hx (Subtype.ext (Perm.ext h))
  have hd : Fintype.card (orbit P i) ∣ b := by
    conv_rhs => rw [← hc,Nat.card_eq_fintype_card]
    exact ⟨_,(card_orbit_mul_card_stabilizer_eq_card_group P i).symm⟩
  have he : Fintype.card (orbit P i) = Fintype.card (Fin b) := by
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · have := Fintype.card_le_one_iff_subsingleton.mp h.le
      exact (hi (congrArg Subtype.val (Subsingleton.elim
        (⟨_,mem_orbit i x⟩ : orbit P i) ⟨i,mem_orbit_self i⟩))).elim
    exact h.trans (Fintype.card_fin b).symm
  have hall (j) : j ∈ orbit P i := by
    obtain ⟨k,rfl⟩ := ((Fintype.bijective_iff_injective_and_card
      (Subtype.val : orbit P i → Fin b)).mpr ⟨Subtype.val_injective,he⟩).2 j
    exact k.property
  exact ⟨fun j k => mem_orbit_iff.mp (mem_orbit_trans (hall k) (mem_orbit_symm.mp (hall j)))⟩

variable {G : Type} [Group G] {p : G →* Perm (Fin b)} {s : G → Bits b}

theorem even_code_mod [NeZero b] (hp : b.Prime) (hb : 5 ≤ b) (hs : Signs p s) (ht : ∀ i j, ∃ g, p g i = j) :
    Nat.card (code p s hs ⊤ ⊓ (parityMap b).ker : Subgroup (Bits b)) ≡ 1 [MOD b] := by
  let K := code p s hs ⊤
  let L := K ⊓ (parityMap b).ker
  have : IsPretransitive p.range (Fin b) := ⟨fun i j => by
    obtain ⟨g,hg⟩ := ht i j
    exact ⟨p.rangeRestrict g,hg⟩⟩
  have hd := (stabilizer p.range (0:Fin b)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_fin] at hd
  have : Fact (Nat.Prime b) := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' b hd
  let P := Subgroup.zpowers x.val
  have hP : Nat.card P = b := (Nat.card_zpowers _).trans
    ((orderOf_injective p.range.subtype p.range.subtype_injective x).trans hx)
  have hle : P ≤ p.range := Subgroup.zpowers_le.mpr x.property
  have := prime_transitive hp P hP
  let act (g : P) (v : L) : L := ⟨fun i => v.val (g.val⁻¹ i),by
    constructor
    · obtain ⟨a,ha⟩ := hle g.property
      obtain ⟨w,hw,he⟩ := shuffle hs v.property.1 (Subgroup.mem_top a)
      have hh : (fun i => v.val (g.val⁻¹ i)) = w := by
        funext i
        obtain ⟨j,rfl⟩ := g.val.surjective i
        simpa only [ha,show g.val⁻¹ (g.val j) = j from g.val.symm_apply_apply j] using
          (he j).symm
      exact hh.symm ▸ hw
    apply MonoidHom.mem_ker.mpr
    exact (Equiv.prod_comp g.val⁻¹ v.val).trans (MonoidHom.mem_ker.mp v.property.2)⟩
  let : MulAction P L := { smul := act, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hfixed (v : fixedPoints P L) : v.val = 1 := by
    have hv (i : Fin b) : v.val.val i = v.val.val 0 := by
      obtain ⟨g,hg⟩ := exists_smul_eq P i (0 : Fin b)
      have hh := congrFun (congrArg Subtype.val (mem_fixedPoints.mp v.property g)) 0
      change v.val.val (g.val⁻¹ 0) = _ at hh
      rwa [show g.val⁻¹ 0 = i from g.val.symm_apply_eq.mpr (Eq.symm hg)] at hh
    have he : ∏ i, v.val.val i = 1 := MonoidHom.mem_ker.mp v.val.property.2
    simp only [hv,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    have h1 : v.val.val 0 = 1 := by
      rcases Int.units_eq_one_or (v.val.val 0) with h|h
      · exact h
      rw [h,(hp.odd_of_ne_two (by omega)).neg_one_pow] at he
      contradiction
    exact Subtype.ext (funext fun i => (hv i).trans h1)
  have hcard : Nat.card (fixedPoints P L) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((hfixed x).trans (hfixed y).symm)⟩,⟨⟨1,mem_fixedPoints.mpr fun _ => rfl⟩⟩⟩
  have hm := (IsPGroup.of_card (p:=b) (n:=1) (show Nat.card P = b^1 by simpa using hP)).card_modEq_card_fixedPoints L
  rw [hcard] at hm
  exact hm

end Lieb.Reduction.PairTransport
