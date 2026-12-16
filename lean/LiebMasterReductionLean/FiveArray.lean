module

public import LiebMasterReductionLean.FiveEnergy
public import LiebMasterReductionLean.PairCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

variable (a b c d e f g h i j : ℝ)

def array : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, a, b, c, d;
     a, 1, e, f, g;
     b, e, 1, h, i;
     c, f, h, 1, j;
     d, g, i, j, 1]

theorem perm_four (A : Square 4) :
    A.permanent =
      A 0 0 * (A.submatrix (Fin.succAbove 0) Fin.succ).permanent +
      A 1 0 * (A.submatrix (Fin.succAbove 1) Fin.succ).permanent +
      A 2 0 * (A.submatrix (Fin.succAbove 2) Fin.succ).permanent +
      A 3 0 * (A.submatrix (Fin.succAbove 3) Fin.succ).permanent := by
  rw [perm_col_zero, Fin.sum_univ_four]

set_option maxHeartbeats 4000000 in
theorem array_total : (array a b c d e f g h i j).permanent = total a b c d e f g h i j := by
  apply Complex.ofReal_injective
  have hcast (B : Matrix (Fin 5) (Fin 5) ℝ) :
      (B.permanent : ℂ) = (B.map Complex.ofReal).permanent := by
    simp [permanent, Complex.ofReal_sum, Complex.ofReal_prod]
  rw [hcast,perm_col_zero,Fin.sum_univ_five]
  simp only [perm_four, perm_three, submatrix_apply, Matrix.map_apply]
  norm_num [array, Fin.succAbove, total, energy, triples, quads, disjoint, quints]
  ring

def offEnergy (A : Square 5) : ℝ := energy ‖A 0 1‖ ‖A 0 2‖ ‖A 0 3‖ ‖A 0 4‖ ‖A 1 2‖ ‖A 1 3‖ ‖A 1 4‖ ‖A 2 3‖ ‖A 2 4‖ ‖A 3 4‖

theorem abs_array {A : Square 5} (hA : A.IsHermitian) (hu : ∀ i, A i i = 1) :
    modulus A = array ‖A 0 1‖ ‖A 0 2‖ ‖A 0 3‖ ‖A 0 4‖ ‖A 1 2‖ ‖A 1 3‖ ‖A 1 4‖ ‖A 2 3‖ ‖A 2 4‖ ‖A 3 4‖ := by
  have hp (i j : Fin 5) : ‖A j i‖ = ‖A i j‖ := by rw [← hA.apply i j, norm_star]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [modulus,array,hu] <;> exact hp _ _

theorem small_perm {A : Square 5} (hA : A.IsHermitian) (hu : ∀ i, A i i = 1)
    (hs : offEnergy A ≤ 27/50) : A.permanent.re < 11/5 := by
  have h : A.permanent.re ≤ (modulus A).permanent :=
    (Complex.re_le_norm _).trans (norm_perm_le _)
  rw [abs_array hA hu, array_total] at h
  refine lt_of_le_of_lt h ?_
  apply small_energy <;> first | exact hs | exact norm_nonneg _

end Five
end Lieb
