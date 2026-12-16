module
public import LiebMasterReductionLean.ShortQuotient

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {n p : ℕ} {H : Subgroup (Perm (Fin n))} [NeZero n]

theorem Minimal.long_partner (h : Minimal H) (hb : SignedBlocks) (i : Fin n)
    (hc : (orbit H i)ᶜ.Nonempty) (hr : RigidImage (orbitAction H i).range)
    (hs : NoCommutingNormals (orbitAction H i).range)
    (hp : p.Prime) (h5 : 5 ≤ p) (hd : p ∣ Nat.card (orbitAction H i).range)
    (h7 : p ≠ 7) :
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧ 2*p < Fintype.card (orbit H j) ∧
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
    exact h7 (short_quotient_exception hp h5 q hq hn hd hi hu
      ((local_tests (h.quarter_restrictions hb)).regular j)).1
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


/-- An orbit of prime size greater than eight forces a composite orbit of
more than twice its size, projecting onto the given orbit action. -/
theorem Minimal.prime_partner (h : Minimal H) (hb : SignedBlocks) (i : Fin n)
    (hc : (orbit H i)ᶜ.Nonempty) (hp : (Nat.card (orbit H i)).Prime)
    (hl : 8 < Nat.card (orbit H i)) :
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧
      2 * Nat.card (orbit H i) < Fintype.card (orbit H j) ∧
      ¬ (Nat.card (orbit H j)).Prime ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
        ¬ Function.Injective q := by
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  let x : orbit H i := ⟨i,mem_orbit_self i⟩
  have hs := prime_no_commuting (H:=(orbitAction H i).range) x hp
    (by rwa [← Nat.card_eq_fintype_card]) ((h.quarter_restrictions hb).images i)
  have hd := (stabilizer (orbitAction H i).range x).index_dvd_card
  rw [index_stabilizer_of_transitive] at hd
  exact h.long_partner hb i hc (prime_rigid i hp) hs hp (by omega) hd (by omega)

theorem Minimal.prime_size (h : Minimal H) (hb : SignedBlocks) (i : Fin n)
    (hc : (orbit H i)ᶜ.Nonempty) (hp : (Nat.card (orbit H i)).Prime)
    (hl : 8 < Nat.card (orbit H i)) : 3 * Nat.card (orbit H i) < n := by
  obtain ⟨j,hd,hj,_⟩ := h.prime_partner hb i hc hp hl
  have hh := disjoint_orbit_bound i j hd
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card (α:=↥(orbit H i))] at hh
  omega

end Lieb.Reduction
