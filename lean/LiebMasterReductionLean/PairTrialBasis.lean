module

public import LiebMasterReductionLean.PairTrial

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

namespace Trial
variable (P : Trial d) (a : Spectrum d) (b : Fin d → ℝ)

def rotate (a : Spectrum d) (M : Square d) := a.U.valᴴ * M * a.U.val

theorem rotate_self : rotate a (a.matrix b) = diagReal b := by
  rw [rotate,Spectrum.matrix]
  simp only [Matrix.mul_assoc]
  rw [show a.U.valᴴ * a.U.val = 1 from a.U.property.1,Matrix.mul_one,
    ← Matrix.mul_assoc,show a.U.valᴴ * a.U.val = 1 from a.U.property.1,Matrix.one_mul]

theorem rotate_psd {M : Square d} (h : M.PosSemidef) : (rotate a M).PosSemidef :=
  h.conjTranspose_mul_mul_same _

theorem rotate_sub (M N : Square d) : rotate a (M-N) = rotate a M - rotate a N := by
  simp only [rotate,Matrix.mul_sub,Matrix.sub_mul]

theorem rotate_mat (v : Fin d → ℝ) :
    rotate a (P.mat v) = a.inner (P.align a) * diagReal v * (a.inner (P.align a))ᴴ := by
  simp only [rotate,mat,Spectrum.inner,align,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem rotate_entry (v : Fin d → ℝ) (i : Fin d) :
    (rotate a (P.mat v) i i).re = ∑ j, P.weights a i j * v j := by
  rw [rotate_mat,Tilt.sum_row,Complex.ofReal_re]
  rfl

theorem dominates (hp : (P.T - a.matrix b).PosSemidef) (i : Fin d) :
    b i ≤ ∑ j, P.weights a i j * P.t j := by
  have h := (Complex.nonneg_iff.mp ((rotate_psd a hp).diag_nonneg (i:=i))).1
  rw [rotate_sub,Matrix.sub_apply,Complex.sub_re,rotate_self,diagReal,diagonal_apply_eq,
    Complex.ofReal_re,T,rotate_entry] at h
  exact sub_nonneg.mp h

theorem trace_local (M : Square d) :
    (a.matrix b * M).trace.re = ∑ i, b i * (rotate a M i i).re := by
  rw [Spectrum.matrix,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm a.U.val]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rotate,Matrix.mul_assoc,diag_apply,diagReal,diagonal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Trial
end PairCov
end Lieb
