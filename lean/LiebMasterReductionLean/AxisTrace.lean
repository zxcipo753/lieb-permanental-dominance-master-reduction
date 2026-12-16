module

public import LiebMasterReductionLean.AxisSpectral

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Axis
open Real Pairs
variable {d b : ℕ}

theorem trace_norm {a : ℕ} (M : Matrix (Fin d) (Fin a) ℂ) :
    (M * Mᴴ).trace.re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,
    ← norm_sq_complex,Complex.ofReal_re]

theorem trace_square_le (M : Square d) : (M * M).trace.re ≤ (M * Mᴴ).trace.re := by
  rw [trace_norm]
  have e (x y : ℂ) : (x*y).re ≤ (‖x‖^2+‖y‖^2)/2 := by
    have h := Complex.re_le_norm (x*y)
    rw [norm_mul] at h
    linarith only [h,sq_nonneg (‖x‖-‖y‖)]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    e (M i j) (M j i)) ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => ‖M j i‖^2)]
  linarith

theorem cross_square (U V : Columns d) :
    (((Uᴴ * V) * (Uᴴ * V)ᴴ) * ((Uᴴ * V) * (Uᴴ * V)ᴴ)).trace.re ≤
      ((Uᴴ * U) * (Uᴴ * V) * (Vᴴ * V) * (Uᴴ * V)ᴴ).trace.re := by
  have h := trace_square_le (U * Uᴴ * (V * Vᴴ))
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h ⊢
  rw [trace_mul_comm U,trace_mul_comm U] at h
  rw [← Matrix.mul_assoc Uᴴ U,trace_mul_comm (Uᴴ * U)]
  simpa only [Matrix.mul_assoc] using h

theorem first_lower (U V : Columns d) (hu : ∀ i, (Uᴴ * U) i i = 1)
    (hv : ∀ i, (Vᴴ * V) i i = 1) :
    energy ((Uᴴ * V) * (Uᴴ * V)ᴴ) ≤
      (firstPrice (Uᴴ * U) (Uᴴ * V) (Vᴴ * V)).re := by
  rw [firstPrice,omitted_corr hu,omitted_corr hv,transpose_transpose,transpose_transpose,
    energy,← Five.trace_norms (posSemidef_self_mul_conjTranspose (Uᴴ * V)).isHermitian]
  exact cross_square U V

end Axis
end Lieb
