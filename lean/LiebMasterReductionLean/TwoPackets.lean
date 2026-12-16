module

public import LiebMasterReductionLean.Volume
public import LiebMasterReductionLean.FiveDiagonal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {n : ℕ}

theorem maxPD_adj (C : Square n) : maxPD Cᴴ = maxPD C := by
  rw [maxPD, maxPD, perm_adjoint, det_conjTranspose, norm_star, norm_star]

theorem determinant_two {A : Pack (n+1) 2} (hA : A.PosSemidef) :
    (block A 0 0).permanent * (block A 1 1).permanent +
      ((‖(block A 0 1).det‖^2 : ℝ) : ℂ) ≤ A.permanent := by
  refine (add_le_add le_rfl (cast_mono ?_)).trans (determinant_gain hA)
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_cast; omega)

theorem maxPD_two {A : Pack (n+1) 2} (hA : A.PosSemidef) :
    ((prices A maxPD).permanent : ℂ) ≤ A.permanent := by
  rw [perm_two]
  change ((maxPD (block A 0 0) * maxPD (block A 1 1) +
    maxPD (block A 0 1) * maxPD (block A 1 0) : ℝ) : ℂ) ≤ _
  rw [pd_diag hA, pd_diag hA, block_adjoint hA 0 1, maxPD_adj, ← sq,
    Complex.ofReal_add, Complex.ofReal_mul, packetP, packetP,
    real_cast (permanent_nonneg (block_psd hA 0)), real_cast (permanent_nonneg (block_psd hA 1))]
  unfold maxPD
  rcases le_total ‖(block A 0 1).permanent‖ ‖(block A 0 1).det‖ with he|he
  · rw [max_eq_right he]
    exact determinant_two hA
  rw [max_eq_left he, norm_sq_complex]
  have h := signed_two hA
  rw [perm_two] at h
  simp only [prices, Matrix.of_apply, block_adjoint hA 0 1, perm_adjoint] at h
  exact h

theorem fifth_two {A : Pack 5 2} (hA : A.PosSemidef) :
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  apply fifth_complete_at hA
  apply le_trans _ (maxPD_two (n := 4) hA)
  apply cast_mono
  apply perm_mono
  · intro i j
    change 0 ≤ if i = j then allowance A i else maxPD (block A i j)
    split
    · exact (fifth_nonneg _).trans (fifth_allowance hA _)
    exact (norm_nonneg _).trans (le_max_left _ _)
  · intro i j
    change (if i = j then allowance A i else maxPD (block A i j)) ≤ maxPD (block A i j)
    split
    · subst j
      rw [pd_diag hA]
      exact allowance_le_p hA _
    exact le_rfl

end Lieb
