module

public import LiebMasterReductionLean.PairPartner
public import LiebMasterReductionLean.FiveAction

/-! An invariant binary code on five transitive positions is either
constant or contains the even code. Count fixed points of a 5-cycle. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode

def parity5 : Bits 5 →* ℤˣ where
  toFun w := ∏ i, w i
  map_one' := by simp
  map_mul' := by intro x y; simp [Finset.prod_mul_distrib]

theorem parity5_card : Nat.card parity5.ker = 16 := by
  have h := Subgroup.card_ker_mul_card_of_surjective (f:=parity5)
    (show Function.Surjective parity5 from fun y => ⟨bit 0 y,total 0 y⟩)
  rw [show Nat.card (Bits 5) = 32 by
    unfold Bits
    rw [Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_units_int,Nat.card_fin]; decide,
    Nat.card_eq_fintype_card (α:=ℤˣ),Fintype.card_units_int] at h
  omega

theorem five_transitive (P : Subgroup (Perm (Fin 5))) (hc : Nat.card P = 5) :
    IsPretransitive P (Fin 5) := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (1 : P)
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ i := by
    by_contra! h
    exact hx (Subtype.ext (Perm.ext h))
  have hd : Fintype.card (orbit P i) ∣ 5 := by
    conv_rhs => rw [← hc,Nat.card_eq_fintype_card]
    exact ⟨_,(card_orbit_mul_card_stabilizer_eq_card_group P i).symm⟩
  have he : Fintype.card (orbit P i) = Fintype.card (Fin 5) := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h|h
    · have := Fintype.card_le_one_iff_subsingleton.mp h.le
      exact (hi (congrArg Subtype.val (Subsingleton.elim
        (⟨_,mem_orbit i x⟩ : orbit P i) ⟨i,mem_orbit_self i⟩))).elim
    exact h.trans (Fintype.card_fin 5).symm
  have hall (j) : j ∈ orbit P i := by
    obtain ⟨k,rfl⟩ := ((Fintype.bijective_iff_injective_and_card
      (Subtype.val : orbit P i → Fin 5)).mpr ⟨Subtype.val_injective,he⟩).2 j
    exact k.property
  exact ⟨fun j k => mem_orbit_iff.mp (mem_orbit_trans (hall k) (mem_orbit_symm.mp (hall j)))⟩

variable {G : Type} [Group G] {p : G →* Perm (Fin 5)} {s : G → Bits 5}

theorem five_code (hs : Signs p s) (ht : ∀ i j, ∃ g, p g i = j) :
    Uniform p s ⊤ ∨ parity5.ker ≤ code p s hs ⊤ := by
  let K := code p s hs ⊤
  let L := K ⊓ parity5.ker
  have : IsPretransitive p.range (Fin 5) := ⟨fun i j => by
    obtain ⟨g,hg⟩ := ht i j
    exact ⟨p.rangeRestrict g,hg⟩⟩
  have hd := (stabilizer p.range (0:Fin 5)).index_dvd_card
  rw [index_stabilizer_of_transitive,Nat.card_fin] at hd
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 5 hd
  let P := Subgroup.zpowers x.val
  have hP : Nat.card P = 5 := (Nat.card_zpowers _).trans
    ((orderOf_injective p.range.subtype p.range.subtype_injective x).trans hx)
  have hle : P ≤ p.range := Subgroup.zpowers_le.mpr x.property
  have := five_transitive P hP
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
    have hv (i : Fin 5) : v.val.val i = v.val.val 0 := by
      obtain ⟨g,hg⟩ := exists_smul_eq P i (0 : Fin 5)
      have hh := congrFun (congrArg Subtype.val (mem_fixedPoints.mp v.property g)) 0
      change v.val.val (g.val⁻¹ 0) = _ at hh
      rwa [show g.val⁻¹ 0 = i from g.val.symm_apply_eq.mpr (Eq.symm hg)] at hh
    have he : ∏ i, v.val.val i = 1 := MonoidHom.mem_ker.mp v.val.property.2
    simp only [hv,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    have h1 : v.val.val 0 = 1 := by
      change v.val.val 0 ^ (2+2+1) = 1 at he
      rw [pow_add,pow_add,sq,Int.units_mul_self,one_mul,pow_one] at he
      exact he
    exact Subtype.ext (funext fun i => (hv i).trans h1)
  have hcard : Nat.card (fixedPoints P L) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((hfixed x).trans (hfixed y).symm)⟩,⟨⟨1,mem_fixedPoints.mpr fun _ => rfl⟩⟩⟩
  have hm := (IsPGroup.of_card (p:=5) (n:=1) (show Nat.card P = 5^1 by simpa using hP)).card_modEq_card_fixedPoints L
  rw [hcard] at hm
  have hd' : Nat.card L ∣ 16 := by
    rw [← parity5_card]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hl := Nat.le_of_dvd (by decide : 0 < 16) hd'
  have hcases : Nat.card L = 1 ∨ Nat.card L = 16 :=
    (by decide : ∀ k : Fin 17, k.val ∣ 16 → k.val ≡ 1 [MOD 5] → k.val = 1 ∨ k.val = 16)
      ⟨Nat.card L,Nat.lt_succ_of_le hl⟩ hd' hm
  rcases hcases with h|h
  · left
    have hsub := (Nat.card_eq_one_iff_unique.mp h).1
    intro g hg pg i j
    obtain ⟨a,ha⟩ := ht i j
    obtain ⟨v,hv,he⟩ := shuffle hs (show s g ∈ K from ⟨g,hg,pg,rfl⟩) (Subgroup.mem_top a)
    have heq : parity5 v = parity5 (s g) := (Equiv.prod_comp (p a) v).symm.trans
      (Finset.prod_congr rfl fun k _ => he k)
    have hm : v * (s g)⁻¹ ∈ L := ⟨K.mul_mem hv (K.inv_mem ⟨g,hg,pg,rfl⟩),
      MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,heq,mul_inv_cancel])⟩
    have hh : v = s g := mul_inv_eq_one.mp (congrArg Subtype.val
      (Subsingleton.elim (⟨_,hm⟩ : L) 1))
    rw [← he i,ha,hh]
  right
  have hL : L = parity5.ker := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h,parity5_card])
  exact hL ▸ (show L ≤ K from inf_le_left)

end Lieb.Reduction.PairTransport
