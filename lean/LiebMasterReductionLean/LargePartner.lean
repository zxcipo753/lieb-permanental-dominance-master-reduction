module
public import LiebMasterReductionLean.DoublePrime
public import LiebMasterReductionLean.JointComparisons

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable [DecidableEq I] [Nonempty I]

/-- A large quotient cannot be supplied by a primitive image on at most 2p
letters. The only imprimitive option there, p pairs, has an abelian kernel. -/
theorem Minimal.large_partner (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty) (hr : RigidImage (orbitAction H i).range)
    (hs : NoCommutingNormals (orbitAction H i).range)
    (hp : p.Prime) (h5 : 5 ≤ p) (hd : p ∣ Nat.card (orbitAction H i).range)
    (hl : p.factorial ≤ 2 * Nat.card (orbitAction H i).range) :
    ∃ j : I, Disjoint (orbit H i) (orbit H j) ∧ 2*p < Fintype.card (orbit H j) ∧
      ¬ (Nat.card (orbit H j)).Prime ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
        ¬ Function.Injective q := by
  obtain ⟨j,hij,q,hq,he,hi⟩ := h.rigid_partner hb i hc hr hs
  have : IsPretransitive (orbitAction H j).range (orbit H j) := ⟨orbit_transitive H j⟩
  have hn : ¬ IsCyclic (orbitAction H i).range := fun _ => h.orbit_nonabelian i inferInstance
  refine ⟨j,hij,?_,fun hj => hi (prime_quotient_injective hj q hq hn),q,hq,he,hi⟩
  rw [← Nat.card_eq_fintype_card]
  have hd' : p ∣ Nat.card (orbitAction H j).range := by
    rw [← Subgroup.card_ker_mul_card_of_surjective hq]
    exact dvd_mul_of_dvd_right hd _
  have hge : 2*p ≤ Nat.card (orbit H j) := by
    by_contra! hu
    exact hu.not_ge (large_quotient_limit (long_prime_primitive hp hd' hu) hp h5 q hq hn hd hl hi)
  apply lt_of_le_of_ne hge
  intro eq
  apply hi (double_prime_quotient _ hp h5 eq.symm q hq hn hd)
  constructor
  intro B hB
  by_contra hnt
  obtain ⟨ha,_,hm⟩ := block_bounds hB hnt
  obtain ⟨hb',hh⟩ := h.all_blocks j B hB hnt
  rw [← Nat.card_eq_fintype_card,← eq] at hm
  rcases prime_block_dvd hB hnt hp hd' with hh'|hh'
  · have := Nat.mul_le_mul hh' hb'
    omega
  have heq : B.ncard = 2 := by
    by_contra! hne
    have := Nat.mul_le_mul (show 3 ≤ B.ncard by omega) hh'
    omega
  rw [heq] at hm
  have hbq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm
  rw [heq,hbq] at hh
  obtain ⟨u,r,hu,_⟩ := hh
  exact h.no_linked_prime_pairs hb hij hs q he hp u r hu

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem five_facts {J : Type} [Fintype J] [DecidableEq J] {T : Subgroup (Perm J)}
    (h5 : Fintype.card J = 5) (ha : alternatingGroup J ≤ T) :
    RigidImage T ∧ NoCommutingNormals T ∧ 5 ∣ Nat.card T ∧ 60 ≤ Nat.card T := by
  obtain ⟨hs,ho⟩ := five_image_facts h5 ha
  refine ⟨giant_rigid (by rw [Nat.card_eq_fintype_card,h5]) ?_,hs,?_⟩
  · convert ha using 2
  rcases ho with ho|ho <;> rw [ho] <;> decide

theorem Minimal.small_partner (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty) (he : Fintype.card (orbit H i) ≤ 6) :
    ∃ j : I, Disjoint (orbit H i) (orbit H j) ∧ 12 ≤ Fintype.card (orbit H j) ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict := by
  have hf : RigidImage (orbitAction H i).range ∧ NoCommutingNormals (orbitAction H i).range ∧
      5 ∣ Nat.card (orbitAction H i).range ∧ 60 ≤ Nat.card (orbitAction H i).range := by
    rcases (h.profile.size i).eq_or_lt with h5|h6
    · exact five_facts h5.symm (h.profile.five i h5.symm)
    have ht := h.profile.primitive i (by omega)
    obtain ⟨hr,hd,hl⟩ := six_rigid (by omega) ht
    exact ⟨hr,six_separated (by omega) ht,hd,hl⟩
  obtain ⟨hr,hs,hd,hl⟩ := hf
  obtain ⟨j,hj,hgt,hp,q,hq,hq',_⟩ := h.large_partner hb i hc hr hs Nat.prime_five le_rfl hd
    (by rw [show Nat.factorial 5 = 120 by decide]; omega)
  refine ⟨j,hj,?_,q,hq,hq'⟩
  by_contra! hu
  apply hp
  rw [Nat.card_eq_fintype_card,show Fintype.card (orbit H j) = 11 by omega]
  decide

end Lieb.Reduction
