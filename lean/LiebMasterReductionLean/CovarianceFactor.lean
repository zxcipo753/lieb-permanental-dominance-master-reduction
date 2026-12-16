module

public import LiebMasterReductionLean.DiagonalRoot

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

open _root_.Lieb.Affine
namespace Trial
variable (P : Trial d) (a : Spectrum d) (b : Fin d → ℝ)

def cross := root b * a.inner (P.align a) * plus P.t

def extra := root b * rotate a (P.T - a.matrix b) * root b

def site (z : Fin d → ℂ) := Q b (a.U.valᴴ *ᵥ z)

def point (z : Fin d → ℂ) := P.U.val *ᵥ dilate P.t z

theorem rotate_one : rotate a 1 = 1 := by
  rw [rotate,Matrix.mul_one]
  exact a.U.property.1

theorem cross_left :
    P.cross a b * (P.cross a b)ᴴ = root b * (1 + diagReal b) * root b + P.extra a b := by
  let R := a.inner (P.align a)
  have h : R * Rᴴ = 1 := by
    rw [show R = a.U.valᴴ * P.U.val by rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc P.U.val,
      show P.U.val * P.U.valᴴ = 1 from P.U.property.2,Matrix.one_mul]
    exact a.U.property.1
  have he : R * plus P.t * (R * plus P.t)ᴴ = 1 + rotate a P.T := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (plus _),plus_sq P.nn,
      Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,h,T,rotate_mat,Matrix.mul_assoc (a.inner (P.align a)) (diagReal P.t)]
  rw [cross,Matrix.mul_assoc (root b),conjTranspose_mul,root_star,
    Matrix.mul_assoc,← Matrix.mul_assoc (_ * plus _),he,← Matrix.mul_assoc,
    extra,rotate_sub,rotate_self,← Matrix.add_mul,← Matrix.mul_add]
  abel_nf

theorem cross_right (hb : ∀ i, 0 ≤ b i) (z : Fin d → ℂ) :
    site a b (P.point z) = (1-∑ i, b i) + quad ((P.cross a b)ᴴ * P.cross a b) z := by
  rw [site,point,← dilate_eq,mulVec_mulVec,mulVec_mulVec,Q_eq,adjoint_form]
  congr 2
  rw [cross,← root_sq hb]
  simp only [Spectrum.inner,align,Matrix.mul_assoc,conjTranspose_mul,root_star]

theorem extra_trace (hb : ∀ i, 0 ≤ b i) :
    (P.extra a b).trace.re = (a.matrix b * (P.T - a.matrix b)).trace.re := by
  rw [extra,trace_mul_cycle,root_sq hb,trace_local]
  simp only [diagReal,Matrix.trace,Complex.re_sum,diag_apply,diagonal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem extra_psd (hp : (P.T - a.matrix b).PosSemidef) : (P.extra a b).PosSemidef := by
  have h := (rotate_psd a hp).mul_mul_conjTranspose_same (root b)
  rwa [root_star] at h

end Trial
end PairCov
end Lieb
