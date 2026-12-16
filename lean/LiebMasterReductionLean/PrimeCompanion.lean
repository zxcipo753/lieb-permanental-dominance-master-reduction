module

public import LiebMasterReductionLean.PrimeQuotient
public import LiebMasterReductionLean.SixMaximal

/-! Prime-degree orbits force a second orbit of at least the same size. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H : Subgroup (Perm I)}

theorem Minimal.prime_companion (h : Minimal H) (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hp : (Nat.card (orbit H i)).Prime) :
    ∃ j : I, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card (orbit H i) ≤ Fintype.card (orbit H j) := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨Q,_,_,f,hf,hq,hk⟩ := h.noncyclic_image i hc (orbitAction H i).rangeRestrict
    (orbitAction H i).rangeRestrict_surjective (MonoidHom.ker_rangeRestrict _)
  have hi := prime_quotient_injective hp f hf hq
  let p := Nat.card (orbit H i)
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ Nat.card H := by
    rw [← (stabilizer H i).card_mul_index,index_stabilizer]
    exact dvd_mul_left _ _
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have hg' : g ≠ 1 := fun he => hp.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr he))
  obtain ⟨j,hj,hm⟩ : ∃ j ∉ orbit H i, g.val j ≠ j := by
    by_contra! he
    have hk' : orbitAction H i g = 1 :=
      congrArg Subtype.val (hi ((hk g he).trans (map_one f).symm))
    apply hg'
    apply Subtype.ext
    apply Perm.ext
    intro j
    by_cases ha : j ∈ orbit H i
    · exact congrArg Subtype.val (DFunLike.congr_fun hk' ⟨j,ha⟩)
    exact he _ ha
  refine ⟨j,Set.disjoint_left.mpr ?_,?_⟩
  · exact fun _ hk hkj => hj (mem_orbit_trans (mem_orbit_symm.mp hkj) hk)
  have hn : orbitAction H j g ≠ 1 := fun he => hm
    (congrArg Subtype.val (DFunLike.congr_fun he (⟨j,mem_orbit_self j⟩ : orbit H j)))
  have hpow : (orbitAction H j g)^p = 1 := by rw [← map_pow,← hg,pow_orderOf_eq_one,map_one]
  have hdv : p ∣ Nat.card (Perm (orbit H j)) := (orderOf_eq_prime hpow hn) ▸
    orderOf_dvd_natCard (orbitAction H j g)
  rw [Nat.card_perm] at hdv
  simpa only [Nat.card_eq_fintype_card] using hp.dvd_factorial.mp hdv

theorem Minimal.coupled_thirteen (h : Minimal H) (hb : SignedBlocks)
    (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hm : ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) :
    13 ≤ Fintype.card I := by
  have hl := h.maximal_degree hb i hc hm
  obtain ⟨j,hj⟩ := hc
  have hu (k : I) (hd : Disjoint (orbit H i) (orbit H k)) :
      Fintype.card (orbit H k) ≤ Fintype.card I - Fintype.card (orbit H i) := by
    have hy : orbit H k ⊆ (orbit H i)ᶜ := fun _ hx he => Set.disjoint_left.mp hd he hx
    have hh := Fintype.card_le_of_injective (Set.inclusion hy) (Set.inclusion_injective hy)
    rwa [Fintype.card_compl_set] at hh
  have := hu j (Set.disjoint_left.mpr (fun _ he hk =>
    hj (mem_orbit_trans (mem_orbit_symm.mp hk) he)))
  have := h.profile.size j
  by_contra! ht
  have hp : (Nat.card (orbit H i)).Prime := by
    rw [Nat.card_eq_fintype_card,show Fintype.card (orbit H i) = 7 by omega]
    decide
  obtain ⟨k,hd,hk⟩ := h.prime_companion i ⟨j,hj⟩ hp
  have := hu k hd
  omega

end Lieb.Reduction
