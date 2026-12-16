module

public import LiebMasterReductionLean.FiveAction

@[expose] public section
open Equiv
open scoped Classical ComplexOrder
namespace Lieb.Reduction

/-- Unconditional dominance through degree five, for all permutation subgroups. -/
theorem upper_below_six : UpperBelow 6 := by
  intro I _ _ _ hc H
  change Upper H
  by_contra hf
  have hd : ¬ Dominance := by
    intro h
    apply hf
    intro V _ _ _ ρ hi A hp
    exact (h I H V ρ hi A hp).2
  obtain ⟨J,_,_,_,N,hm⟩ := minimal_failure hd
  obtain ⟨K,hK,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  exact hf (hm.degree I (hc.trans_le hK.degree_ge_six) H)

end Lieb.Reduction
