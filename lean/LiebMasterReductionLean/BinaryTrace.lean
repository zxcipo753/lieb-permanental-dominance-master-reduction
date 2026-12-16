module

public import LiebMasterReductionLean.SupportedSigns
public import LiebMasterReductionLean.SparseUnsigned

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Binary
open Real
variable {b : ℕ} {A : Pack 2 b}

theorem block_identity (A : Pack 2 2) :
    let B := block A 0 0
    let C := block A 1 1
    let X := block A 0 1
    let Y := block A 1 0
    A.permanent = B.permanent * C.permanent + X.permanent * Y.permanent +
      (Y * reflected B * X * reflected C).trace := by
  let G := A.submatrix pairing.symm pairing.symm
  have he : paired G = A := by ext i j; simp [paired,G]
  have hh := two_pair_identity G
  dsimp only at hh
  rw [he,show G.permanent = A.permanent from perm_reindex _ _] at hh
  exact hh

theorem trace_gain {B C : Square 2} (hp : B.PosSemidef) (hq : C.PosSemidef)
    (X : Square 2) :
    ((2 * √(B.det.re*C.det.re) * ‖X.det‖ : ℝ) : ℂ) ≤
      (Xᴴ * reflected B * X * reflected C).trace := by
  rw [mul_assoc]
  apply trace_two_mul_lower ((reflected_psd hp).conjTranspose_mul_mul_same X)
    (reflected_psd hq)
  have hh := mul_nonneg (Complex.nonneg_iff.mp hp.det_nonneg).1 (Complex.nonneg_iff.mp hq.det_nonneg).1
  rw [mul_pow,Real.sq_sqrt hh,Complex.ofReal_mul,Complex.ofReal_mul,norm_sq_complex,
    real_cast hp.det_nonneg,real_cast hq.det_nonneg,det_mul,det_mul,reflected_det,
    reflected_det,det_conjTranspose,Complex.star_def]
  exact le_of_eq (by ring)

theorem gain {A : Pack 2 2} (hp : A.PosSemidef) :
    packetP A 0 * packetP A 1 + 2 * √((block A 0 0).det.re * (block A 1 1).det.re) *
      ‖(block A 0 1).det‖ ≤ A.permanent.re := by
  have he := block_identity A
  dsimp only at he
  rw [he,block_adjoint hp 0 1,perm_adjoint,← norm_sq_complex,Complex.add_re,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,← (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hp 0))).2,
    zero_mul,sub_zero]
  have hh := Complex.re_le_re (trace_gain (block_psd hp 0) (block_psd hp 1) (block A 0 1))
  rw [Complex.ofReal_re] at hh
  unfold packetP
  linarith only [hh,sq_nonneg ‖(block A 0 1).permanent‖]

end Binary
end Lieb
