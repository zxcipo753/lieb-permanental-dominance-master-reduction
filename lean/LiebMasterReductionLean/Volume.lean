module

public import LiebMasterReductionLean.FirstTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {n : ℕ}

theorem trace_of_volume {W : Square (n+1)} (hW : W.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (h : ((t^(n+1) : ℝ) : ℂ) ≤ W.det) :
    (((↑(n+1 : ℕ) : ℝ) * t : ℝ) : ℂ) ≤ W.trace := by
  let x := hW.isHermitian.eigenvalues
  have hx : ∀ i, 0 ≤ x i := hW.eigenvalues_nonneg
  have hd : t^(n+1) ≤ ∏ i, x i := by
    rw [hW.isHermitian.det_eq_prod_eigenvalues] at h
    change _ ≤ ∏ i, (x i : ℂ) at h
    rw [← Complex.ofReal_prod] at h
    exact Complex.re_le_re h
  have hpos : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) x
    (fun _ _ => by norm_num) (by simp; positivity) (fun i _ => hx i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hm
  have he := Real.rpow_le_rpow (pow_nonneg ht _) hd (inv_nonneg.mpr hpos.le)
  rw [Real.pow_rpow_inv_natCast ht (by omega)] at he
  have ht' := (le_div_iff₀ hpos).mp (he.trans hm)
  rw [hW.isHermitian.trace_eq_sum_eigenvalues]
  change _ ≤ ∑ i, (x i : ℂ)
  rw [← Complex.ofReal_sum, mul_comm]
  exact cast_mono ht'

theorem first_volume {B Y : Square (n+1)} (C : Square (n+1))
    (hB : B.PosSemidef) (hY : Y.PosSemidef) (hC : ((‖C.det‖^2 : ℝ) : ℂ) ≤ B.det * Y.det) :
    ((↑(n+1 : ℕ) * ‖C.det‖^2 : ℝ) : ℂ) ≤ firstPrice B C Y := by
  obtain ⟨U,hu⟩ := gram_factor (omitted_psd hB).transpose
  let M := C * (omitted Y)ᵀ * Cᴴ
  have hm : M.PosSemidef := (omitted_psd hY).transpose.mul_mul_conjTranspose_same C
  have he : firstPrice B C Y = (U * M * Uᴴ).trace := by
    rw [trace_mul_cycle, hu]
    unfold M firstPrice
    simp only [Matrix.mul_assoc]
  rw [he]
  apply trace_of_volume (hm.mul_mul_conjTranspose_same _) (sq_nonneg _)
  have hd : (U * M * Uᴴ).det =
      (omitted B).det * (omitted Y).det * ((‖C.det‖^2 : ℝ) : ℂ) := by
    have e := congrArg Matrix.det hu
    rw [det_mul, det_transpose] at e
    unfold M
    rw [det_mul, det_mul, det_mul, det_mul, det_transpose, det_conjTranspose C,
      ← e, norm_sq_complex]
    ring
  rw [hd, pow_succ, Complex.ofReal_mul, Complex.ofReal_pow]
  have h0 : 0 ≤ ((‖C.det‖ ^ 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
  apply mul_le_mul_of_nonneg_right _ h0
  refine (pow_le_pow_left₀ h0 hC n).trans ?_
  rw [mul_pow]
  exact mul_le_mul (omitted_volume hB) (omitted_volume hY) (pow_nonneg hY.det_nonneg _)
    (omitted_psd hB).det_nonneg

/-- In particular the strict determinant case in (3.2) holds with gain
five. There are no unit-norm or linear-independence assumptions. -/
theorem determinant_gain {A : Pack (n+1) 2} (hA : A.PosSemidef) :
    (block A 0 0).permanent * (block A 1 1).permanent +
      ((↑(n+1 : ℕ) * ‖(block A 0 1).det‖^2 : ℝ) : ℂ) ≤ A.permanent := by
  refine le_trans (add_le_add le_rfl ?_) (packets_with_first hA)
  exact first_volume _ (block_psd hA 0) (block_psd hA 1)
    (psd_edge_complex (determinant_kernel_psd hA) 0 1)

end Lieb
