module

public import LiebMasterReductionLean.OrbitFrames
public import LiebMasterReductionLean.SolvableS2WrS4Complete

/-! Small packets in a least failure. The four-letter input is shared by
the deletion of entire orbits and the transfer to larger block systems. -/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction LiebSolvable
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def FourVector := HasPropertyP (⊤ : Subgroup (Perm (Fin 4)))

theorem vector_four_of (h4 : FourVector) (hc : Fintype.card I ≤ 4)
    (H : Subgroup (Perm I)) {A : Matrix I I ℂ} (hp : A.PosSemidef) : VectorAt H A := by
  rcases hc.eq_or_lt with h|h
  · exact vector_of_property (Fintype.equivFinOfCardEq h) (fun _ => Subgroup.mem_top _) h4 hp
  exact vector_three hp _ (by omega)

theorem vector_packets (h4 : FourVector) [IsPretransitive H I]
    {B : Set I} (hB : IsBlock H B) (hnt : ¬ IsTrivialBlock B)
    (ha : B.ncard ≤ 4) (hb : (orbit H B).ncard ≤ 4)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) : VectorAt H A := by
  obtain ⟨hl,ht,_⟩ := block_bounds hB hnt
  have hn : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  by_cases h : (orbit H B).ncard ≤ B.ncard + 1
  · refine vector_block hB hn rfl rfl ?_ ht hb h hp
    intro C hC
    exact (vectorAt_iff_gram _ _).mp (vector_four_of h4 (by simpa using ha) _ hC)
  obtain ⟨e,he⟩ := block_label hB hn (show B.ncard = 2 by omega)
    (show (orbit H B).ncard = 4 by omega)
  refine vector_of_property e ?_ hasPropertyP_s2WrS4 hp
  intro g
  obtain ⟨σ,τ,hg⟩ := he g
  exact ⟨σ,τ,hg⟩

theorem Minimal.set_five_of (h : Minimal H) (h4 : FourVector) (s : Set I) (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) : 5 ≤ Fintype.card s := by
  by_contra! hc
  exact h.no_vector_set s hn hs (fun _ hp => vector_four_of h4 (by omega) _ hp)

theorem Minimal.large_packet (h : Minimal H) (h4 : FourVector) (i : I)
    {B : Set (orbit H i)} (hB : IsBlock (orbitAction H i).range B) (hnt : ¬ IsTrivialBlock B) :
    5 ≤ B.ncard ∨ 5 ≤ (orbit (orbitAction H i).range B).ncard := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  by_contra! hn
  apply h.no_vector_set _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
  exact fun _ hp => vector_packets h4 hB hnt (by omega) (by omega) hp

theorem Minimal.primitive_small (h : Minimal H) (h4 : FourVector) (i : I)
    (hc : Fintype.card (orbit H i) < 10) :
    IsPreprimitive (orbitAction H i).range (orbit H i) := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  constructor
  intro B hB
  by_contra hnt
  obtain ⟨ha,hb,hm⟩ := block_bounds hB hnt
  have h1 := Nat.mul_le_mul_left B.ncard hb
  have h2 := Nat.mul_le_mul_right (orbit (orbitAction H i).range B).ncard ha
  have := h.large_packet h4 i hB hnt
  omega

end Lieb.Reduction
