module

public import LiebMasterReductionLean.SmallPackets

/-! Constraints on the orbit images after small packet deletion. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

structure OrbitProfile (H : Subgroup (Perm I)) : Prop where
  size : ∀ i : I, 5 ≤ Fintype.card (orbit H i)
  five : ∀ i : I, Fintype.card (orbit H i) = 5 →
    alternatingGroup (orbit H i) ≤ (orbitAction H i).range
  packets : ∀ (i : I) (B : Set (orbit H i)), IsBlock (orbitAction H i).range B →
    ¬ IsTrivialBlock B → 5 ≤ B.ncard ∨ 5 ≤ (orbit (orbitAction H i).range B).ncard
  primitive : ∀ i : I, Fintype.card (orbit H i) < 10 →
    IsPreprimitive (orbitAction H i).range (orbit H i)
  solvable : ∀ i : I, Group.IsSolvable (orbitAction H i).range → 7 ≤ Fintype.card (orbit H i)
  affine : ∀ i : I, IsQuasiPreprimitive (orbitAction H i).range (orbit H i) →
    Group.IsSolvable (orbitAction H i).range →
      let d := Fintype.card (orbit H i)
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 16

theorem Minimal.profile_of (h : Minimal H) (h4 : FourVector) : OrbitProfile H := by
  have hs (i : I) := h.set_five_of h4 _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
  have hl (i : I) (hv : Group.IsSolvable (orbitAction H i).range) :
      7 ≤ Fintype.card (orbit H i) := by
    by_contra! hc
    have := hs i
    exact h.nonsolvable_five_six i (by omega) hv
  refine ⟨hs,h.five_orbit,fun i _ => h.large_packet h4 i,h.primitive_small h4,hl,?_⟩
  intro i hq hv
  have ha := h.solvable_degrees i hq hv
  have := hl i hv
  unfold AffineDegree at ha
  dsimp
  omega

theorem OrbitProfile.coupled [Nonempty I] (p : OrbitProfile H) (h : Minimal H)
    (hb : SignedBlocks) (ht : ¬ ∀ i j : I, ∃ g : H, g.val i = j) :
    11 ≤ Fintype.card I ∧ (Group.IsSolvable H → 14 ≤ Fintype.card I) := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun j => Fintype.card (orbitAction H j).range) Finset.univ_nonempty
  obtain ⟨j,hj⟩ : (orbit H i)ᶜ.Nonempty := by
    by_contra hn
    have hall (j : I) : j ∈ orbit H i := by
      by_contra he
      exact hn ⟨j,he⟩
    exact ht (fun j k => mem_orbit_iff.mp (mem_orbit_trans (hall k) (mem_orbit_symm.mp (hall j))))
  have hx : 6 ≤ Fintype.card (orbit H i) := by
    rcases (p.size i).eq_or_lt with he|hl
    · obtain ⟨k,_,hk⟩ := h.giant_larger hb i ⟨j,hj⟩
        (by rw [Nat.card_eq_fintype_card,← he]) (p.five i he.symm)
      exact (hk.not_ge (hm k (Finset.mem_univ k))).elim
    exact hl
  have hy : orbit H j ⊆ (orbit H i)ᶜ := fun _ hk hki =>
    hj (mem_orbit_trans (mem_orbit_symm.mp hk) hki)
  have hh := Fintype.card_le_of_injective (Set.inclusion hy) (Set.inclusion_injective hy)
  rw [Fintype.card_compl_set] at hh
  have := p.size j
  refine ⟨by omega,?_⟩
  intro hs
  have hu (k : I) := p.solvable k
    (Group.isSolvable_of_surjective (orbitAction H k).rangeRestrict_surjective)
  have := hu i
  have := hu j
  omega

end Lieb.Reduction
