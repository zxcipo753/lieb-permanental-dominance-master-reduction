module

public import LiebMasterReductionLean.Deletion
public import LiebMasterReductionLean.Fifth

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J : Type} {a b : ℕ}

theorem perm_reindex [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {R : Type} [CommSemiring R] (A : Matrix J J R) (e : I ≃ J) :
    (A.submatrix e e).permanent = A.permanent := by
  rw [permanent, permanent, ← Equiv.sum_comp e.permCongr (fun g => ∏ i, A (g i) i)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.prod_comp e (fun j => A (e.permCongr g j) j)]
  simp

theorem single_packet (A : Pack a 1) :
    (block A 0 0).permanent = A.permanent :=
  perm_reindex A (Equiv.uniqueProd (Fin a) (Fin 1)).symm

theorem real_cast {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2

theorem psd_edge {A : Matrix I I ℂ} (hA : A.PosSemidef) (i j : I) :
    (‖A i j‖ ^ 2 : ℝ) ≤ (A i i).re * (A j j).re := by
  have h := (hA.submatrix ![i,j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  change 0 ≤ A i i * A j j - A i j * A j i at h
  rw [← hA.isHermitian.apply j i, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  have he : A i i * A j j = (((A i i).re * (A j j).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, real_cast hA.diag_nonneg, real_cast hA.diag_nonneg]
  rw [he] at h
  exact Complex.re_le_re (sub_nonneg.mp h)

theorem psd_edge_complex {A : Matrix I I ℂ} (hA : A.PosSemidef) (i j : I) :
    ((‖A i j‖ ^ 2 : ℝ) : ℂ) ≤ A i i * A j j := by
  have h := cast_mono (psd_edge hA i j)
  rwa [Complex.ofReal_mul, real_cast hA.diag_nonneg, real_cast hA.diag_nonneg] at h

theorem pd_edge {A : Pack a b} (hA : A.PosSemidef) (i j : Fin b) :
    maxPD (block A i j) ^ 2 ≤ packetP A i * packetP A j := by
  have hdet (k : Fin b) : (block A k k).det.re ≤ packetP A k :=
    (packet_sandwich hA k).1.trans (packet_sandwich hA k).2
  unfold maxPD
  rcases le_total ‖(block A i j).permanent‖ ‖(block A i j).det‖ with h|h
  · rw [max_eq_right h]
    refine (psd_edge (determinant_kernel_psd hA) i j).trans ?_
    exact mul_le_mul (hdet i) (hdet j)
      (Complex.nonneg_iff.mp (block_psd hA j).det_nonneg).1 (packetP_nonneg hA i)
  · rw [max_eq_left h]
    exact psd_edge (signed_kernel_psd hA) i j

theorem pd_diag {A : Pack a b} (hA : A.PosSemidef) (i : Fin b) :
    maxPD (block A i i) = packetP A i := by
  rw [maxPD, norm_eq_re (permanent_nonneg (block_psd hA i)),
    norm_eq_re (block_psd hA i).det_nonneg]
  exact max_eq_left ((packet_sandwich hA i).1.trans (packet_sandwich hA i).2)

theorem allowance_le_p {A : Pack 5 b} (hA : A.PosSemidef) (i : Fin b) :
    allowance A i ≤ packetP A i := by
  have hp := packetP_nonneg hA i
  refine max_le ?_ (by linarith)
  calc
    _ ≤ packetP A i ^ (3 / 5 : ℝ) * packetP A i ^ (2 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (packetQ_nonneg hA i) (packet_sandwich hA i).2 (by norm_num))
        (Real.rpow_nonneg hp _)
    _ = packetP A i := by
      by_cases h : packetP A i = 0
      · simp [h, Real.zero_rpow (by norm_num : (3 / 5 : ℝ) ≠ 0)]
      rw [← Real.rpow_add (lt_of_le_of_ne hp (Ne.symm h))]
      norm_num

theorem quintic_single {A : Pack 5 1} (hA : A.PosSemidef) :
    fifthChain A (fifthDiag A) ∧
    ∀ d : Fin 1 → ℝ, (∀ i, d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  have h (d : Fin 1 → ℝ) (hd : d 0 ≤ packetP A 0) :
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
    rw [← single_packet A, permanent_eq_elem_of_subsingleton _ 0]
    change ((if (0 : Fin 1) = 0 then d 0 else maxPD (block A 0 0) : ℝ) : ℂ) ≤ _
    rw [ite_eq_left rfl]
    exact (cast_mono hd).trans (real_cast (permanent_nonneg (block_psd hA 0))).le
  exact ⟨⟨fifth_first _, h _ ((fifth_le_maxPD _).trans (pd_diag hA _).le)⟩,
    fun d hd => h d ((hd _).trans (allowance_le_p hA _))⟩

end Lieb
