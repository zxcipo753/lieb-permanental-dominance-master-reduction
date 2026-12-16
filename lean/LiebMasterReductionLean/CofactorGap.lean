module

public import LiebMasterReductionLean.SmallBase
public import LiebMasterReductionLean.GiantLines

/-!
# Off-diagonal cofactors of a correlation matrix

Border a common principal matrix by one new row and one new column.
The difference between the leading determinant term and the bordered
determinant is a positive kernel in the two border indices.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction.Minors

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def addSlot (f : Fin n → I) (i : I) : Fin (n+1) → I := Fin.cons i f

omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_zero (f : Fin n → I) (i : I) : addSlot f i 0 = i := rfl
omit [Fintype I] [DecidableEq I] in
@[simp] theorem add_succ (f : Fin n → I) (i : I) (k : Fin n) :
    addSlot f i k.succ = f k := by simp [addSlot]

def gap (A : Matrix I I ℂ) (f : Fin n → I) : Matrix I I ℂ := Matrix.of fun i j =>
  A i j * (A.submatrix f f).det - (A.submatrix (addSlot f i) (addSlot f j)).det

omit [Fintype I] [DecidableEq I] in
theorem gap_psd (hp : A.PosSemidef) (f : Fin n → I) : (gap A f).PosSemidef := by
  cases n with
  | zero =>
    have he : gap A f = 0 := by
      ext i j
      simp [gap,det_isEmpty]
    rw [he]
    exact PosSemidef.zero
  | succ n =>
    let w (k : Fin (n+1)) := f ∘ k.succAbove
    let M := Matrix.of fun i j => (A.submatrix (w i) (w j)).det
    have hm : M.PosSemidef := by
      have h := (character_facts (lineRep (signLine (Fin n)))).1
      rw [line_character] at h
      unfold M
      simp_rw [← det_line]
      exact packet_kernel_psd hp w _ h
    let Y := Matrix.of fun (k : Fin (n+1)) (i : I) => (-1:ℂ)^k.val * A i (f k)
    have he : (gap A f)ᵀ = Yᴴ * M * Y := by
      ext j i
      let B := A.submatrix (addSlot f i) (addSlot f j)
      have ht (u v : Fin (n+1)) :
          (B.submatrix u.succ.succAbove Fin.succ).submatrix Fin.succ v.succAbove =
          A.submatrix (w u) (w v) := by
        rw [minor_eq]
        ext r s
        simp [B,omitSlot,w]
      have hb : B.submatrix Fin.succ Fin.succ = A.submatrix f f := by ext; simp [B]
      change A i j * _ - B.det = _
      rw [det_succ_column_zero B, Fin.sum_univ_succ,Fin.succAbove_zero,hb]
      have h₀ : B 0 0 = A i j := rfl
      rw [h₀,Fin.val_zero,pow_zero,one_mul,sub_add_cancel_left,← Finset.sum_neg_distrib,
        Matrix.mul_assoc]
      simp only [Matrix.mul_apply,conjTranspose_apply,Y,of_apply,star_mul,star_pow,star_neg,star_one,
        hp.isHermitian.apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [det_succ_row_zero]
      simp only [ht,B,submatrix_apply,add_succ,add_zero,Fin.succ_succAbove_zero,M,of_apply,
        Fin.val_succ,pow_succ,Finset.mul_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [← transpose_transpose (gap A f),he]
    exact (hm.conjTranspose_mul_mul_same _).transpose

omit [Fintype I] [DecidableEq I] in
theorem border_bound (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (f : Fin n → I) (i j : I)
    (hd : (A.submatrix (addSlot f i) (addSlot f i)).det.re ≤
      (A.submatrix (addSlot f j) (addSlot f j)).det.re) :
    ‖(A.submatrix (addSlot f i) (addSlot f j)).det‖ ≤
      ‖A i j‖ + (1 - (A.submatrix (addSlot f i) (addSlot f i)).det.re) := by
  have hg := gap_psd hp f
  have hh := psd_edge hg i j
  have hx : (gap A f j j).re ≤ (gap A f i i).re := by
    simp only [gap,of_apply,hu,one_mul,Complex.sub_re]
    exact sub_le_sub_left hd _
  have hn := (Complex.nonneg_iff.mp (hg.diag_nonneg (i:=i))).1
  have he : ‖gap A f i j‖ ≤ (gap A f i i).re := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hn
    rw [sq (gap A f i i).re]
    exact hh.trans (mul_le_mul_of_nonneg_left hx hn)
  have hb : ‖(A.submatrix f f).det‖ ≤ 1 := by
    rw [norm_eq_re (hp.submatrix f).det_nonneg]
    simpa [hu] using Complex.re_le_re (diagonal_sandwich (hp.submatrix f)).1
  have he' := he.trans (show (gap A f i i).re ≤ 1 -
      (A.submatrix (addSlot f i) (addSlot f i)).det.re by
    simp only [gap,of_apply,hu,one_mul,Complex.sub_re]
    exact sub_le_sub ((Complex.re_le_norm _).trans hb) le_rfl)
  rw [show (A.submatrix (addSlot f i) (addSlot f j)).det =
    A i j * (A.submatrix f f).det - gap A f i j by simp [gap]]
  refine (norm_sub_le _ _).trans (add_le_add ?_ he')
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hb

end Lieb.Reduction.Minors
