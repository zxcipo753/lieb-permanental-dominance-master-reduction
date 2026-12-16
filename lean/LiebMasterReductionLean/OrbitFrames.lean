module

public import LiebMasterReductionLean.BlockFrame
public import LiebMasterReductionLean.BelowSix
public import LiebMasterReductionLean.OrbitRestrictions

@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem vector_imprimitive_nine [IsPretransitive H I] (hc : Fintype.card I = 9)
    (ht : ¬ IsPreprimitive H I) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    VectorAt H A := by
  by_contra hn
  apply ht
  constructor
  intro B hB
  by_contra hnt
  obtain ⟨ha,hb,hm⟩ := block_bounds hB hnt
  rw [hc] at hm
  have hl := Nat.mul_le_mul_left B.ncard hb
  have he : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  have h3 : B.ncard = 3 := by
    by_contra hh
    have hd : B.ncard = 2 ∨ B.ncard = 4 := by omega
    rcases hd with h|h <;> rw [h] at hm <;> omega
  rw [h3] at hm
  apply hn
  refine vector_block hB he h3 rfl ?_ hb (by omega) (by omega) hp
  intro C hC
  exact (vectorAt_iff_gram _ _).mp (vector_three hC _ (Fintype.card_fin _).le)

theorem Minimal.primitive_six_nine (h : Minimal H) (i : I)
    (hc : Fintype.card (orbit H i) = 6 ∨ Fintype.card (orbit H i) = 9) :
    IsPreprimitive (orbitAction H i).range (orbit H i) := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  by_contra ht
  apply h.no_vector_set _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
  intro A hp
  rcases hc with hd|hd
  · exact vector_imprimitive_six hd ht hp
  exact vector_imprimitive_nine hd ht hp

theorem Minimal.nonsolvable_five_six (h : Minimal H) (i : I)
    (hc : Fintype.card (orbit H i) = 5 ∨ Fintype.card (orbit H i) = 6) :
    ¬ Group.IsSolvable (orbitAction H i).range := by
  intro hs
  rcases hc with hd|hd
  · have hn : 5 ≤ Nat.card (orbit H i) := by rw [Nat.card_eq_fintype_card, hd]
    have : IsSimpleGroup (alternatingGroup (orbit H i)) := alternatingGroup.isSimpleGroup hn
    have hv : Group.IsSolvable (alternatingGroup (orbit H i)) :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (h.five_orbit i hd))
    have hw : IsMulCommutative (alternatingGroup (orbit H i)) :=
      isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
    have := alternatingGroup.isMulCommutative_iff_card_le_three.mp hw
    omega
  have := h.primitive_six_nine i (.inl hd)
  have hf := h.solvable_degrees i inferInstance hs
  simp [AffineDegree,hd] at hf

end Lieb.Reduction
