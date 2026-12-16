module

public import LiebMasterReductionLean.VectorDeletion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem quadratic_row_bound {M : Matrix I I ℂ} (hm : M.IsHermitian)
    {a : ℝ} (hr : ∀ i, ∑ j, ‖M i j‖ ≤ a) (x : I → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ x‖ ≤ a * ∑ i, ‖x i‖^2 := by
  let F (i j) := ‖M i j‖ * ‖x i‖^2
  have hF : ∑ i, ∑ j, F i j ≤ a * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold F
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hd (i j) : ‖star (x i) * (M i j * x j)‖ ≤ (F i j + F j i)/2 := by
    have he : ‖M j i‖ = ‖M i j‖ := by rw [← hm.apply i j,norm_star]
    unfold F
    rw [he,norm_mul,norm_mul,norm_star]
    linarith only [mul_nonneg (norm_nonneg (M i j)) (sq_nonneg (‖x i‖-‖x j‖))]
  simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hd i j)).trans ?_)
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => F j i)]
  rw [← Finset.mul_sum]
  linarith only [hF]

omit [DecidableEq I] in
theorem norm_square_sum (x : I → ℂ) : (↑(∑ i, ‖x i‖^2) : ℂ) = star x ⬝ᵥ x := by
  rw [Complex.ofReal_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,← norm_cast (star_mul_self_nonneg (x i)),norm_mul,norm_star,sq]

theorem diagonal_bound {M : Matrix I I ℂ} (hm : M.PosSemidef)
    {z : ℂ} (hz : 0 ≤ z) (hr : ∀ i, ∑ j, ‖M i j‖ ≤ ‖z‖) :
    (z • (1 : Matrix I I ℂ) - M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (((PosSemidef.one : (1 : Matrix I I ℂ).PosSemidef).smul hz).isHermitian.sub hm.isHermitian) ?_
  intro x
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  have he := cast_mono (quadratic_row_bound hm.isHermitian hr x)
  rwa [norm_cast (hm.dotProduct_mulVec_nonneg x),Complex.ofReal_mul,norm_cast hz,norm_square_sum] at he

theorem vector_of_absolute {A : Matrix I I ℂ} (hp : A.PosSemidef) {T : Subgroup (Perm I)}
    (ha : ∑ g : T, ‖term A g.val‖ ≤ A.permanent.re) : VectorAt T A := by
  let M : Matrix T T ℂ := Matrix.of fun g h => term A (h*g⁻¹).val
  have hh : M.PosSemidef := positive_term hp T.subtype
  have hr (i : T) : ∑ j, ‖M i j‖ ≤ ‖A.permanent‖ := by
    refine le_trans (le_of_eq ?_) (ha.trans (Complex.re_le_norm _))
    exact Equiv.sum_comp (Equiv.mulRight i⁻¹) (fun g : T => ‖term A g.val‖)
  have hd := diagonal_bound hh (permanent_nonneg hp) hr
  unfold VectorAt Positive
  convert hd using 1
  ext i j
  simp only [M,of_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    mul_inv_eq_one,eq_comm (a:=j) (b:=i),mul_ite,mul_one,mul_zero]

end Reduction
end Lieb
