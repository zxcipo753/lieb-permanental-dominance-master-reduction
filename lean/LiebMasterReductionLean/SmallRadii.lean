module

public import LiebMasterReductionLean.PairBudget

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace TwoEnds
open Real Route Discount SparseRow
variable {a b k : ℕ} {A : Pack a b} {M : Matrix (Fin b) (Fin b) ℝ}

variable {T : Matrix (Fin (b+2)) (Fin (b+2)) ℝ}

theorem erase_two (hn : ∀ i j, 0 ≤ T i j) (hd : ∀ i, T i i = 0)
    (hr : ∀ i, radius T i ≤ 1/2) (i : Fin (b+2)) (j : Fin (b+1))
    (hc : Cap T (√(T i (i.succAbove j)))) :
    (1+T).permanent ≤ (1+2*T i (i.succAbove j)) * (1+face (face T i) j).permanent := by
  let p := T i (i.succAbove j)
  have hp := hn i (i.succAbove j)
  have hu : ∀ x y, T x y ≤ p := fun x y => (Real.sqrt_le_sqrt_iff hp).mp (hc x y)
  have ht := minor (B:=face T i) (fun _ _ => hn _ _) (fun _ => hd _) (subrow hn hr i)
    hp (fun _ _ => hu _ _) j
  have ho : 0 ≤ toll p := div_nonneg hp (by unfold p; positivity)
  refine (minor hn hd hr hp hu i).trans
    ((mul_le_mul_of_nonneg_left ht (add_nonneg zero_le_one ho)).trans ?_)
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (toll_square hp)
    (positive (M:=face (face T i) j) (fun _ _ => hn _ _))

theorem small (h : Budget A M k) (hr : ∀ i, radius M i ≤ 1/2) :
    (1+M).permanent ≤ A.permanent.re^k := by
  induction b using Nat.twoStepInduction with
  | zero => simp [permanent_isEmpty]
  | one =>
    rw [permanent_eq_elem_of_subsingleton _ 0,Minors.unit h.diag]
    have hf := h.unit 0
    rw [← value_single,show ({0} : Finset (Fin 1)) = Finset.univ by decide,value_univ] at hf
    exact one_le_pow₀ hf
  | more b ih _ =>
    obtain ⟨i,j,hh⟩ := largest h.diag
    refine (erase_two h.nn h.diag hr i j hh).trans (h.cover i j ?_)
    exact ih ((h.delete i).delete j) (subrow (h.delete i).nn (subrow h.nn hr i) j)

end TwoEnds
end Lieb
