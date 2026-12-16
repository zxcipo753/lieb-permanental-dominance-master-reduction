module

public import LiebMasterReductionLean.QuarticReplacement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairAxes.Spectrum
open Real Tilt _root_.Lieb.Affine Fock PairCov PairCov.Trial Axis
variable {d : ℕ} (S : Spectrum d) {X : Columns d}

variable {a L : ℝ}
theorem column_mass (hu : ∀ i, (Xᴴ*X) i i = 1)
    (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ)) : ∑ i, S.f i = L := by
  rw [← S.trace_matrix,h,trace_smul,trace_mul_comm,Matrix.trace,Fin.sum_univ_two,
    diag_apply,diag_apply,hu,hu,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.one_re]
  ring

theorem quad_scale (r : ℝ) (M : Square d) (z : Fin d → ℂ) :
    quad ((r:ℂ) • M) z = r * quad M z := by
  rw [quad,quad,smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem quad_outer (X : Columns d) (z : Fin d → ℂ) :
    quad (X*Xᴴ) z = ∑ i, ‖proj (fun k => X k i) z‖^2 := by
  rw [quad,← mulVec_mulVec,dotProduct_mulVec,
    show star z ᵥ* X = star (Xᴴ *ᵥ z) by rw [star_mulVec,conjTranspose_conjTranspose],
    ← show (square (Xᴴ *ᵥ z) : ℂ) = star (Xᴴ *ᵥ z) ⬝ᵥ (Xᴴ *ᵥ z) from square_cast _,
    Complex.ofReal_re]
  rfl

theorem quartic_product (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ))
    (hp : L^2 * (Xᴴ*X).permanent.re = 2) (a : ℝ) :
    quartic X (S.matrix (fun i => (2*a)*S.f i)) a = ∏ i, linearTerm (a*L) X i := by
  have he : 2 * (Xᴴ*X).permanent.re⁻¹ = L^2 := by
    rw [← div_eq_mul_inv,div_eq_iff (by intro hz; rw [hz,mul_zero] at hp; norm_num at hp)]
    exact hp.symm
  funext z
  rw [quartic,matrix_scale,h,quad_scale,quad_scale,quad_outer,Fin.sum_univ_two,
    normalized,Pi.smul_apply,smul_eq_mul,roots,Fin.prod_univ_two,
    Fin.prod_univ_two,Pi.mul_apply,linearTerm,linearTerm]
  linear_combination a^2 * ‖proj (fun k => X k 0) z‖^2 * ‖proj (fun k => X k 1) z‖^2 * he

def Admissible (a L : ℝ) : Prop := ∀ i, S.f i ≠ 0 → a ≤ (1+2*a*L)*S.f i

theorem product_below (hu : ∀ i, (Xᴴ*X) i i = 1) (hp : 0 < (Xᴴ*X).permanent.re)
    (hf : S.matrix S.f = F X)
    (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ)) (he : L^2 * (Xᴴ*X).permanent.re = 2)
    (ha : 0 < a) (hs : S.Admissible a L) :
    Below ((1+2*a*L+2*a^2)⁻¹ • ∏ i, linearTerm (a*L) X i) (normalized X) := by
  rw [← S.quartic_product h he a]
  refine S.quartic_below hu hp hf _ ?_ (fun i => mul_nonneg (by positivity) (S.nn i)) ?_ a
  · rw [← Finset.mul_sum,S.column_mass hu h]
  intro i
  by_cases hi : S.f i = 0
  · simp [hi]
  linarith only [mul_le_mul_of_nonneg_right (hs i hi) (S.nn i)]

end PairAxes.Spectrum
end Lieb
