module

public import LiebMasterReductionLean.Prices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {n : ℕ}

theorem perm_col_zero (A : Square (n+1)) :
    A.permanent = ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  cases n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n =>
    rw [Matrix.permanent, ← Equiv.sum_comp Perm.decomposeFin'.symm
      (fun g => ∏ r, A (g r) r), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Perm.decomposeFin'_symm, Perm.decomposeFin'Symm_zero,
      Perm.decomposeFin'Symm_succ, submatrix_apply]

theorem perm_row_zero (A : Square (n+1)) :
    A.permanent = ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← permanent_transpose, perm_col_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (A 0 j * ·) (permanent_transpose (A.submatrix Fin.succ j.succAbove))

def tailMatrix (A : Square (n+1)) : Square n := A.submatrix Fin.succ Fin.succ

def omitSlot (i : Fin (n+1)) (r : Fin n) : Fin (n+2) := (i.succAbove r).succ

theorem minor_eq (A : Square (n+2)) (i j : Fin (n+1)) :
    (A.submatrix i.succ.succAbove Fin.succ).submatrix Fin.succ j.succAbove =
      A.submatrix (omitSlot i) (omitSlot j) := by
  ext r s
  simp [omitSlot]

/-- The first-row exchange is a quadratic form in a permanent kernel
on all lists obtained by omitting one more slot. -/
theorem perm_exchange {A : Square (n+2)} (hA : A.PosSemidef) :
    A.permanent = A 0 0 * (tailMatrix A).permanent +
      star (fun i : Fin (n+1) => A 0 i.succ) ⬝ᵥ
        (Matrix.of fun i j => (A.submatrix (omitSlot i) (omitSlot j)).permanent) *ᵥ
          (fun i : Fin (n+1) => A 0 i.succ) := by
  rw [perm_col_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [perm_row_zero, Pi.star_apply, hA.isHermitian.apply]
  simp only [mulVec, dotProduct, of_apply, submatrix_apply, Fin.succ_succAbove_zero, minor_eq]
  exact congrArg (A i.succ 0 * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The alternating expansion has the opposite sign. -/
theorem det_exchange {A : Square (n+2)} (hA : A.PosSemidef) :
    A.det = A 0 0 * (tailMatrix A).det -
      star (fun i : Fin (n+1) => (-1 : ℂ) ^ i.val * A 0 i.succ) ⬝ᵥ
        (Matrix.of fun i j => (A.submatrix (omitSlot i) (omitSlot j)).det) *ᵥ
          (fun i : Fin (n+1) => (-1 : ℂ) ^ i.val * A 0 i.succ) := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, Fin.val_zero,
    pow_zero, one_mul, sub_eq_add_neg, dotProduct, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_succ_row_zero, Pi.star_apply, star_mul, hA.isHermitian.apply, star_pow, star_neg, star_one]
  simp only [mulVec, dotProduct, of_apply, submatrix_apply, Fin.succ_succAbove_zero, minor_eq,
    Fin.val_succ, pow_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem perm_single_cut {A : Square (n+1)} (hA : A.PosSemidef) :
    A 0 0 * (tailMatrix A).permanent ≤ A.permanent := by
  cases n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n =>
    rw [perm_exchange hA]
    exact le_add_of_nonneg_right ((permanent_kernel_psd hA omitSlot).dotProduct_mulVec_nonneg _)

theorem det_single_cut {A : Square (n+1)} (hA : A.PosSemidef) :
    A.det ≤ A 0 0 * (tailMatrix A).det := by
  cases n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n =>
    rw [det_exchange hA]
    have hm := line_minor hA
    exact sub_le_self _ (hm.dotProduct_mulVec_nonneg _)
where
  line_minor {m : ℕ} {B : Square (m+2)} (hB : B.PosSemidef) :
      (Matrix.of fun i j => (B.submatrix (omitSlot i) (omitSlot j)).det).PosSemidef := by
    have h := (character_facts (lineRep (signLine (Fin m)))).1
    rw [line_character] at h
    simp_rw [← det_line]
    exact packet_kernel_psd hB omitSlot _ h

/-- Hadamard's determinant bound and the permanent analogue, with no
nonsingularity or normalization requirement. -/
theorem diagonal_sandwich {A : Square n} (hA : A.PosSemidef) :
    A.det ≤ ∏ r, A r r ∧ (∏ r, A r r) ≤ A.permanent := by
  induction n with
  | zero => simp [Matrix.det_isEmpty, Matrix.permanent_isEmpty]
  | succ n ih =>
    obtain ⟨hd, hp⟩ := ih (A := tailMatrix A) (hA.submatrix _)
    rw [Fin.prod_univ_succ]
    exact ⟨(det_single_cut hA).trans (mul_le_mul_of_nonneg_left hd hA.diag_nonneg),
      (mul_le_mul_of_nonneg_left hp hA.diag_nonneg).trans (perm_single_cut hA)⟩

theorem packet_sandwich {a b : ℕ} {A : Pack a b} (hA : A.PosSemidef) (i : Fin b) :
    (block A i i).det.re ≤ packetQ A i ∧ packetQ A i ≤ packetP A i := by
  have h := block_psd hA i
  obtain ⟨hd, hp⟩ := diagonal_sandwich h
  have he : (packetQ A i : ℂ) = ∏ r, block A i i r r := by
    rw [packetQ, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun _ _ => Complex.ext rfl
      (Complex.nonneg_iff.mp h.diag_nonneg).2
  rw [← he] at hd hp
  exact ⟨Complex.re_le_re hd, Complex.re_le_re hp⟩

end Lieb
