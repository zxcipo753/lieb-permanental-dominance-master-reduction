module
public import LiebMasterReductionLean.MixedComparison

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {i j : Fin n}

def SevenEight (H : Subgroup (Perm (Fin n))) (i j : Fin n) : Prop :=
  (orbit H i)ᶜ = orbit H j ∧ Nat.card (orbit H i) = 7 ∧ Nat.card (orbit H j) = 8 ∧
    ¬ RegularNormal (orbitAction H i).range ∧
    ¬ Group.IsSolvable (orbitAction H i).range ∧
    ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
      q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
      Nat.card q.ker = 8 ∧ ∀ y : orbit H j, Function.Bijective fun u : q.ker => u.val.val y

variable [NeZero n]

theorem Minimal.seven_eight (h : Minimal H) (hb : SignedBlocks)
    (hc : CoupledOrbits H) (he : (orbit H i)ᶜ = orbit H j)
    (hi : Fintype.card (orbit H i) = 7) (hj : Fintype.card (orbit H j) < 14) :
    SevenEight H i j := by
  have h7 : Nat.card (orbit H i) = 7 := Nat.card_eq_fintype_card.trans hi
  have hp : (Nat.card (orbit H i)).Prime := by rw [h7]; decide
  obtain ⟨q,hs,hq,hf⟩ := hc.opposite_quotient (h.restrictions hb) he (prime_rigid i hp)
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  have : IsPretransitive (orbitAction H j).range (orbit H j) := ⟨orbit_transitive H j⟩
  let x : orbit H i := ⟨i,mem_orbit_self i⟩
  have hd := (stabilizer (orbitAction H i).range x).index_dvd_card
  rw [index_stabilizer_of_transitive,h7] at hd
  obtain ⟨_,h8,hk,hb'⟩ := short_quotient_exception (by decide : Nat.Prime 7) (by decide)
    q hs (fun _ => (hc.images i).2 inferInstance) hd hf (by rwa [Nat.card_eq_fintype_card])
    ((local_tests (h.quarter_restrictions hb)).regular j)
  have hn : ¬ RegularNormal (orbitAction H i).range := by
    intro hr
    apply h.failure
    intro V _ _ _ ρ hir A hA
    by_contra hx
    obtain ⟨B,hw,hy⟩ := h.witness hir hA hx
    exact hy (mixed_comparison he h7 h8 hr hq hb' ρ hw.psd hw.unit)
  refine ⟨he,h7,h8,hn,?_,q,hs,hq,hk,hb'⟩
  have : Nonempty (orbit H i) := ⟨x⟩
  have : Nontrivial (orbitAction H i).range := Finite.one_lt_card_iff_nontrivial.mp
    (by have := Nat.le_of_dvd Nat.card_pos hd; omega)
  have := h.profile.primitive i (by omega)
  exact fun ha => hn (solvable_regular inferInstance ha)

theorem Minimal.small_split (h : Minimal H) (hb : SignedBlocks)
    (ht : ¬ TransitiveLetters H) (hn : n ≤ 16) :
    (n = 15 ∧ ∃ i j, SevenEight H i j) ∨
    (n = 16 ∧ ∃ i j : Fin n, (orbit H i)ᶜ = orbit H j ∧
      Fintype.card (orbit H i) = 8 ∧ Fintype.card (orbit H j) = 8) := by
  have hc := (h.cases_fin hb).resolve_left (fun h' => ht h'.1)
  unfold TransitiveLetters at ht
  push Not at ht
  obtain ⟨i,j,hij⟩ := ht
  have hd := complement_disjoint (show j ∉ orbit H i from fun h => by
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp h
    exact hij g hg)
  obtain ⟨he,hd',hi,hj⟩ := h.two_orbits hb (by simpa using hn) hd
  rw [Fintype.card_fin] at hd'
  by_cases h7 : Fintype.card (orbit H i) = 7
  · have hs := h.seven_eight hb hc he h7 (by omega)
    have hh := hs.2.2.1
    rw [Nat.card_eq_fintype_card] at hh
    exact Or.inl ⟨by omega,i,j,hs⟩
  by_cases h7' : Fintype.card (orbit H j) = 7
  · have hs := h.seven_eight hb hc (i:=j) (j:=i) (by rw [← he,compl_compl]) h7' (by omega)
    have hh := hs.2.2.1
    rw [Nat.card_eq_fintype_card] at hh
    exact Or.inl ⟨by omega,j,i,hs⟩
  exact Or.inr ⟨by omega,i,j,he,by omega,by omega⟩

end Lieb.Reduction
