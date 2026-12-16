module

public import LiebMasterReductionLean.LowShadow

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def loss (M : Square d) (v : Fin d → ℂ) :=
  square (M *ᵥ v) / quad M v

theorem square_mul (hp : M.PosSemidef) (v : Fin d → ℂ) :
    square (M *ᵥ v) = quad (M*M) v := by
  rw [quad,← mulVec_mulVec]
  change square (M *ᵥ v) = (proj v (M *ᵥ (M *ᵥ v))).re
  rw [← proj_symmetric hp,← square_cast,Complex.ofReal_re]

theorem shadow_trace (M : Square d) (v : Fin d → ℂ) :
    (shadow M v).trace.re = M.trace.re - loss M v := by
  rw [shadow,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,axis_trace,loss,div_eq_mul_inv]
  ring

theorem shadow_eval (M : Square d) (v z : Fin d → ℂ) :
    quad (shadow M v) z = quad M z - ‖proj (M *ᵥ v) z‖^2 / quad M v := by
  rw [shadow,quad,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero,div_eq_inv_mul,← axis_value]
  rfl

theorem shadow_bound (hp : M.PosSemidef) (hu : (ceiling d - M).PosSemidef) (v) :
    (ceiling d - shadow M v).PosSemidef := by
  rw [shadow,sub_sub_eq_add_sub,add_sub_right_comm]
  exact hu.add ((axis_psd _).smul (cast_mono (inv_nonneg.mpr (quad_nn hp v))))

theorem product_mat (P : Trial d) (u w : Fin d → ℝ) :
    P.mat u * P.mat w = P.mat (fun i => u i*w i) := by
  simp only [Trial.mat,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.U.valᴴ P.U.val,show P.U.valᴴ*P.U.val = 1 from P.U.property.1,
    Matrix.one_mul,← Matrix.mul_assoc (diagReal u)]
  simp only [diagReal,diagonal_mul_diagonal,Complex.ofReal_mul]

theorem quad_mat (P : Trial d) (u : Fin d → ℝ) (z : Fin d → ℂ) :
    quad (P.mat u) z = ∑ i, u i * ‖(P.U.valᴴ *ᵥ z) i‖^2 := by
  have h := adjoint_form P.U.valᴴ (diagReal u) z
  rw [conjTranspose_conjTranspose,diag_quad] at h
  exact h.symm

end Low
end Lieb
