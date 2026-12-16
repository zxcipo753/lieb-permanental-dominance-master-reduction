module

public import LiebMasterReductionLean.DeleteStep

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow

variable {a b : ℕ}

def twice (i : Fin (b+2)) (j : Fin (b+1)) :
    Fin b ≃ ↥({i,i.succAbove j}ᶜ : Finset (Fin (b+2))) := by
  let f : Fin b → ↥({i,i.succAbove j}ᶜ : Finset (Fin (b+2))) := fun k =>
    ⟨i.succAbove (j.succAbove k), by
      simp [Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff]⟩
  refine Equiv.ofBijective f ⟨fun k l h => ?_,fun r => ?_⟩
  · exact Fin.succAbove_right_injective (Fin.succAbove_right_injective (congrArg Subtype.val h))
  rcases r with ⟨r,hr⟩
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hr.1
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq (fun e : s = j => hr.2 (congrArg _ e))
  exact ⟨t,rfl⟩

theorem double_value (A : Pack a (b+2)) (i : Fin (b+2)) (j : Fin (b+1)) :
    packetValue A {i,i.succAbove j}ᶜ =
      (deletePacket (deletePacket A i) j).permanent.re := by
  let e := (twice i j).prodCongr (Equiv.refl (Fin a))
  rw [packetValue,← mixed_reindex A _ _ e e,mixed_eq]
  rfl

theorem double_cut {A : Pack a (b+2)} (hp : A.PosSemidef) (i : Fin (b+2)) (j : Fin (b+1)) :
    packetValue A {i,i.succAbove j} * (deletePacket (deletePacket A i) j).permanent.re ≤
      A.permanent.re := by
  have h := value_union hp (disjoint_compl_right (a := ({i,i.succAbove j} : Finset (Fin (b+2)))))
  rwa [double_value,Finset.union_compl,value_univ] at h

end SparseRow
end Lieb
