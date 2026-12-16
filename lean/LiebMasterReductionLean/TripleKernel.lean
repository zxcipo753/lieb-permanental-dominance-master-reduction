module

public import LiebMasterReductionLean.TripleScalar

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

theorem psd_two {M : Square 2} (h : M.IsHermitian) (ht : 0 ≤ M.trace)
    (hd : 0 ≤ M.det) : M.PosSemidef := by
  rw [h.trace_eq_sum_eigenvalues,Fin.sum_univ_two] at ht
  rw [h.det_eq_prod_eigenvalues,Fin.prod_univ_two] at hd
  let x := h.eigenvalues 0
  let y := h.eigenvalues 1
  change 0 ≤ (x:ℂ)+(y:ℂ) at ht
  change 0 ≤ (x:ℂ)*(y:ℂ) at hd
  rw [← Complex.ofReal_add] at ht
  rw [← Complex.ofReal_mul] at hd
  have he : 0 ≤ x+y := Complex.re_le_re ht
  have hp : 0 ≤ x*y := Complex.re_le_re hd
  have hx : 0 ≤ x := by
    by_contra! h₁
    exact (mul_neg_of_neg_of_pos h₁ (by linarith only [h₁,he] : 0 < y)).not_ge hp
  have hy : 0 ≤ y := by
    by_contra! h₁
    exact (mul_neg_of_pos_of_neg (by linarith only [h₁,he] : 0 < x) h₁).not_ge hp
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  fin_cases i
  · exact hx
  exact hy

def kernel (x y z : ℝ) (u : ℂ) : Square 2 :=
  !![(x:ℂ)+z+u+star u,-((x:ℂ)+u);
      -((x:ℂ)+star u),(x:ℂ)+y+u+star u]

theorem hermitian (x y z : ℝ) (u : ℂ) : (kernel x y z u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [kernel] <;> ring

theorem kernel_det (x y z : ℝ) (u : ℂ) : (kernel x y z u).det =
    ((x*y+y*z+z*x+2*(x+y+z)*u.re+4*u.re^2-‖u‖^2 : ℝ) : ℂ) := by
  have he : 2*(u.re:ℂ) = u + star u := by
    rw [Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [Complex.ofReal_sub,norm_sq_complex]
  simp only [det_fin_two,kernel,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val',
    Matrix.of_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  linear_combination (-(x:ℂ)-y-z-2*(u.re:ℂ)-u-star u)*he

end Three
end Lieb
