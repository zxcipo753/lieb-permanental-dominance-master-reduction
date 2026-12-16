module

public import LiebMasterReductionLean.BarrierDeletion
public import LiebMasterReductionLean.Prices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
variable {I : Type} [DecidableEq I] {S H : Finset I} {N M : Matrix I I ℝ}
def restrict (N : Matrix I I ℝ) (S : Finset I) : Matrix ↥S ↥S ℝ :=
  N.submatrix Subtype.val Subtype.val

def Z (N : Matrix I I ℝ) (S : Finset I) := part (1+N) S

theorem restrict_add (N : Matrix I I ℝ) (S : Finset I) :
    restrict (1+N) S = 1+restrict N S := by
  simp only [restrict,submatrix_add,Pi.add_apply,submatrix_one _ Subtype.val_injective]

theorem Z_restrict (N : Matrix I I ℝ) (S : Finset I) :
    Z N S = (1+restrict N S).permanent := by rw [← restrict_add]; rfl

theorem Z_one (hn : ∀ i j, 0 ≤ N i j) (S : Finset I) : 1 ≤ Z N S := by
  rw [Z_restrict,← permanent_one (n:=↥S) (R:=ℝ)]
  exact perm_mono (fun i j => by rw [Matrix.one_apply]; split <;> norm_num)
    fun i j => le_add_of_nonneg_right (hn i.val j.val)

theorem Z_pos (hn : ∀ i j, 0 ≤ N i j) (S : Finset I) : 0 < Z N S :=
  zero_lt_one.trans_le (Z_one hn S)

theorem Z_empty (N : Matrix I I ℝ) : Z N ∅ = 1 := by
  have he : IsEmpty ↥(∅ : Finset I) := by infer_instance
  rw [Z_restrict,show 1 + restrict N ∅ = 1 from Subsingleton.elim _ _,permanent_one]

theorem Z_univ [Fintype I] (N : Matrix I I ℝ) :
    Z N Finset.univ = (1+N).permanent :=
  perm_reindex (1+N) (show ↥(Finset.univ : Finset I) ≃ I from
    ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩)

def without (i : ↥S) : ↥({i}ᶜ : Finset ↥S) ≃ ↥(S.erase i.val) where
  toFun j := ⟨j.val.val, Finset.mem_erase.mpr
    ⟨fun e => Finset.mem_compl.mp j.property (Finset.mem_singleton.mpr (Subtype.ext e)),j.val.property⟩⟩
  invFun j := ⟨⟨j.val,(Finset.mem_erase.mp j.property).2⟩,Finset.mem_compl.mpr
    fun e => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val (Finset.mem_singleton.mp e))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Z_erase (N : Matrix I I ℝ) (i : ↥S) :
    Z (restrict N S) {i}ᶜ = Z N (S.erase i.val) := by
  rw [Z,← restrict_add,Z]
  exact perm_reindex (restrict (1+N) (S.erase i.val)) (without i)

end Barrier
end Lieb
