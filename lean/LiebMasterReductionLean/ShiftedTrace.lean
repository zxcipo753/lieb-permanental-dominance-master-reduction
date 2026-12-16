module

public import LiebMasterReductionLean.InitialCuts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Four
open scoped Matrix.Norms.L2Operator

theorem quadratic_cap {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ} (hm : ‖M‖ ≤ 7/10)
    (v : Fin b → ℝ) : (v ⬝ᵥ M *ᵥ v) ≤ 7/10 * ∑ i, v i^2 := by
  have he := l2_opNorm_mulVec M v
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq] at he
  simp only [Real.norm_eq_abs,sq_abs] at he
  have ht := he.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ v (M *ᵥ v)).trans
    ((mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [mul_left_comm, ← sq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem triangle_square (a A b B c C : ℝ) :
    (a*b*c+a*B*C+A*b*C+A*B*c)^2 ≤
      2*(a^2+A^2)*(b^2+B^2)*(c^2+C^2) := by
  linarith only [sq_nonneg ((a*b+A*B)*C - (a*B+A*b)*c),
    mul_nonneg (sq_nonneg (a*B-A*b)) (show 0 ≤ c^2+C^2 by positivity),
    mul_nonneg (sq_nonneg (a*b-A*B)) (show 0 ≤ c^2+C^2 by positivity)]

theorem triangle_small {a A b B c C : ℝ} (h : a^2+A^2+(b^2+B^2)+(c^2+C^2) ≤ 3/8) :
    6*(a*b*c+a*B*C+A*b*C+A*B*c) ≤ a^2+A^2+(b^2+B^2)+(c^2+C^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh := amgm (show 0 ≤ a^2+A^2 by positivity)
    (show 0 ≤ b^2+B^2 by positivity) (show 0 ≤ c^2+C^2 by positivity)
  linarith only [hh, triangle_square a A b B c C,
    mul_le_mul_of_nonneg_right h (sq_nonneg (a^2+A^2+(b^2+B^2)+(c^2+C^2)))]

set_option maxHeartbeats 1300000 in
/-- Test the operator estimate on the four columns of M + I/5.
The small-energy range uses Cauchy–Schwarz on opposite edge pairs. -/
theorem triangle_operator {M : Matrix (Fin 4) (Fin 4) ℝ} (hs : M.IsSymm)
    (hd : ∀ i, M i i = 0) (hm : ‖M‖ ≤ 7/10) :
    6*(M 0 1*M 0 2*M 1 2+M 0 1*M 1 3*M 0 3+M 2 3*M 0 2*M 0 3+
      M 2 3*M 1 3*M 1 2) ≤ M 0 1^2+M 2 3^2+(M 0 2^2+M 1 3^2)+(M 1 2^2+M 0 3^2) := by
  by_cases h : M 0 1^2+M 2 3^2+(M 0 2^2+M 1 3^2)+(M 1 2^2+M 0 3^2) ≤ 3/8
  · exact triangle_small h
  have h₀ := quadratic_cap hm ![1/5,M 0 1,M 0 2,M 0 3]
  have h₁ := quadratic_cap hm ![M 0 1,1/5,M 1 2,M 1 3]
  have h₂ := quadratic_cap hm ![M 0 2,M 1 2,1/5,M 2 3]
  have h₃ := quadratic_cap hm ![M 0 3,M 1 3,M 2 3,1/5]
  norm_num [dotProduct,mulVec,Fin.sum_univ_four,hd,hs.apply 0 1,hs.apply 0 2,hs.apply 0 3,
    hs.apply 1 2,hs.apply 1 3,hs.apply 2 3] at h₀ h₁ h₂ h₃
  linarith only [h,h₀,h₁,h₂,h₃]

end Four
end Lieb
