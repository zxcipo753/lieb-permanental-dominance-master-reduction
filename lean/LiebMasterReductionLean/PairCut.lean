module

public import LiebMasterReductionLean.TwoByTwo

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

theorem perm_three (A : Square 3) :
    A.permanent = A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 1 0 * (A 0 1 * A 2 2 + A 0 2 * A 2 1) +
      A 2 0 * (A 0 1 * A 1 2 + A 0 2 * A 1 1) := by
  rw [perm_col_zero, Fin.sum_univ_three]
  simp only [perm_two]
  rfl

set_option maxHeartbeats 1000000 in
/-- Split the 24 permutations by the number of rows crossing the cut.
The middle trace accounts for the 16 one-exchange permutations. -/
theorem two_pair_identity (G : Square 4) :
    let A := paired G
    let B := block A 0 0
    let C := block A 1 1
    let X := block A 0 1
    let Y := block A 1 0
    G.permanent = B.permanent * C.permanent + X.permanent * Y.permanent +
      (Y * reflected B * X * reflected C).trace := by
  intro A B C X Y
  rw [perm_col_zero, Fin.sum_univ_four]
  simp only [perm_three, perm_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    reflected, submatrix_apply, transpose_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hb : B = !![G 0 0, G 0 1; G 1 0, G 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hc : C = !![G 2 2, G 2 3; G 3 2, G 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hx : X = !![G 0 2, G 0 3; G 1 2, G 1 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hy : Y = !![G 2 0, G 2 1; G 3 0, G 3 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hb,hc,hx,hy]
  norm_num [Fin.succAbove]
  ring

theorem block_adjoint {a b : ℕ} {A : Pack a b} (hA : A.PosSemidef) (i j : Fin b) :
    block A j i = (block A i j)ᴴ := by
  ext r s
  exact (hA.isHermitian.apply _ _).symm

theorem perm_adjoint {a : ℕ} (A : Square a) : Aᴴ.permanent = star A.permanent := by
  rw [permanent, perm_rows, star_sum]
  simp only [star_prod, conjTranspose_apply]

theorem modulus_adjoint {a : ℕ} (A : Square a) : modulus Aᴴ = (modulus A)ᵀ := by
  ext i j
  simp [modulus]

theorem pair_lower {G : Square 4} (hG : G.PosSemidef) :
    let A := paired G
    let X := block A 0 1
    (block A 0 0).permanent * (block A 1 1).permanent +
      ((‖X.permanent‖ ^ 2 + 2 * ‖X.det‖ ^ 2 : ℝ) : ℂ) ≤ G.permanent := by
  intro A X
  have hA : A.PosSemidef := hG.submatrix pairing
  have hd := psd_edge_complex (determinant_kernel_psd hA) 0 1
  have h := exchange_two_lower (X := X) (block_psd hA 0) (block_psd hA 1) hd
  have he := two_pair_identity G
  dsimp only at he
  rw [he, block_adjoint (i := 0) (j := 1) hA, perm_adjoint, Complex.ofReal_add,
    norm_sq_complex, ← add_assoc]
  exact add_le_add_right h _

theorem pair_diag_upper {G : Square 4} (hG : G.PosSemidef) :
    (pairAbs G : ℂ) ≤ G.permanent := by
  have hA : (paired G).PosSemidef := hG.submatrix pairing
  refine le_trans ?_ (pair_lower hG)
  rw [pair_unsigned, perm_two]
  simp only [prices, of_apply, Complex.ofReal_add, Complex.ofReal_mul,
    two_modulus_diag (block_psd hA 0), two_modulus_diag (block_psd hA 1)]
  rw [block_adjoint hA 0 1, modulus_adjoint, permanent_transpose, ← Complex.ofReal_mul, ← sq]
  refine add_le_add_right ?_ _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply cast_mono
  exact (two_modulus_le _).trans (by linarith [sq_nonneg ‖(block (paired G) 0 1).det‖])

theorem pair_single {A : Pack 4 1} (hA : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hA
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [permanent_eq_elem_of_subsingleton _ 0, ← single_packet A]
  exact pair_diag_upper (block_psd hA 0)

end Lieb
