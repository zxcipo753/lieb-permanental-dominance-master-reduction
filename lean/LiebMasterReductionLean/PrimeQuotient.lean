module

public import LiebMasterReductionLean.SixNormals
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Proper quotients of prime-degree permutation groups

A nontrivial normal subgroup is transitive. Its Sylow subgroup at the
degree is a regular cycle. Frattini's argument realizes the quotient
on the normalizer of this cycle, modulo its centralizer.
-/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)}

theorem prime_centralizer (hp : (Nat.card I).Prime) (P : Subgroup H)
    (hc : Nat.card P = Nat.card I) : Subgroup.centralizer (P : Set H) ≤ P := by
  have ht : 1 < Nat.card P := hc.symm ▸ hp.one_lt
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp ht
  have : Fact (Nat.card P).Prime := ⟨hc.symm ▸ hp⟩
  have : IsCyclic P := isCyclic_of_prime_card rfl
  obtain ⟨x,hx⟩ := exists_ne (1 : P)
  obtain ⟨i,hi⟩ : ∃ i : I, x.val.val i ≠ i := by
    by_contra! he
    exact hx (Subtype.ext (Subtype.ext (Perm.ext he)))
  have hd : Fintype.card (orbit P i) ∣ Fintype.card P :=
    ⟨_,(card_orbit_mul_card_stabilizer_eq_card_group P i).symm⟩
  have hv : Fintype.card (orbit P i) = Fintype.card I := by
    rw [← Nat.card_eq_fintype_card (α := P),hc] at hd
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · have := Fintype.card_le_one_iff_subsingleton.mp h.le
      exact (hi (congrArg Subtype.val (Subsingleton.elim
        (⟨_,mem_orbit i x⟩ : orbit P i) ⟨i,mem_orbit_self i⟩))).elim
    exact h.trans Nat.card_eq_fintype_card
  have hall : ∀ j : I, ∃ g : P, g.val.val i = j := by
    intro j
    obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card
      (Subtype.val : orbit P i → I)).mpr ⟨Subtype.val_injective,hv⟩).2 j
    exact mem_orbit_iff.mp (hk ▸ k.property : j ∈ orbit P i)
  intro g hg
  obtain ⟨a,ha⟩ := hall (g.val i)
  suffices g = a.val by exact this.symm ▸ a.property
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨b,rfl⟩ := hall j
  have he : b.val * a.val = a.val * b.val := congrArg Subtype.val (mul_comm' b a)
  exact (DFunLike.congr_fun (congrArg Subtype.val
    (Subgroup.mem_centralizer_iff.mp hg b.val b.property).symm) i).trans
      ((congrArg b.val.val ha.symm).trans (DFunLike.congr_fun (congrArg Subtype.val he) i))

theorem prime_quotient_injective [IsPretransitive H I] (hp : (Nat.card I).Prime)
    {Q : Type} [Group Q] (f : H →* Q) (hs : Function.Surjective f)
    (hn : ¬ IsCyclic Q) : Function.Injective f := by
  by_contra hi
  have ht : IsPreprimitive H I := IsPreprimitive.of_prime_card hp
  have := transitive_normal (H := H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hi)
  have : Nonempty I := (Nat.card_pos_iff.mp hp.pos).1
  let i := Classical.arbitrary I
  have hd := (stabilizer f.ker i).index_dvd_card
  rw [index_stabilizer_of_transitive] at hd
  let p := Nat.card I
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let P := Subgroup.zpowers x.val
  have hc : Nat.card P = p := (Nat.card_zpowers _).trans
    ((orderOf_injective f.ker.subtype f.ker.subtype_injective x).trans hx)
  have hl : P ≤ f.ker := Subgroup.zpowers_le.mpr x.property
  have hu : ¬ p ∣ P.index := by
    have hd := H.card_subgroup_dvd_card
    rw [Nat.card_perm,← P.card_mul_index,hc] at hd
    change p * P.index ∣ p.factorial at hd
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    change p = _ at hk
    have he : p.factorial = p * k.factorial := by rw [hk,Nat.factorial_succ]
    rw [he] at hd
    intro h
    have hh := hp.dvd_factorial.mp (h.trans (Nat.dvd_of_mul_dvd_mul_left hp.pos hd))
    change p ≤ k at hh
    omega
  have hw : Subgroup.normalizer P ⊔ f.ker = ⊤ :=
    ((IsPGroup.of_card (show Nat.card P = p^1 by simpa using hc)).toSylow hu).normalizer_sup_eq_top' hl
  let r := P.normalizerMonoidHom.rangeRestrict
  let t := f.comp (Subgroup.normalizer P).subtype
  have hr : r.ker ≤ t.ker := by
    rw [MonoidHom.ker_rangeRestrict,Subgroup.normalizerMonoidHom_ker]
    exact fun _ hx => hl (prime_centralizer hp P hc hx)
  let u := MonoidHom.liftOfSurjective r P.normalizerMonoidHom.rangeRestrict_surjective ⟨t,hr⟩
  have he : u.comp r = t := MonoidHom.liftOfRightInverse_comp ..
  have : IsCyclic P := isCyclic_of_prime_card hc
  have : Fact (Nat.card P).Prime := ⟨hc.symm ▸ hp⟩
  let e := (IsCyclic.mulAutMulEquiv P).symm
  have : IsCyclic (MulAut P) := isCyclic_of_surjective e e.surjective
  apply hn
  apply isCyclic_of_surjective u
  intro y
  obtain ⟨g,rfl⟩ := hs y
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ Subgroup.normalizer P ⊔ f.ker by rw [hw]; trivial)
  refine ⟨r ⟨a,ha⟩,?_⟩
  rw [← MonoidHom.comp_apply,he,map_mul,MonoidHom.mem_ker.mp hb,mul_one]
  rfl

end Lieb.Reduction
