module

public import LiebMasterReductionLean.ThreePackets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Four

theorem amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  linarith only [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (show 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 by positivity),
    mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
    mul_nonneg hz (sq_nonneg (x-y))]

theorem tri_square (a A b B c C : ℝ) :
    (a*b*c + a*B*C + A*b*C + A*B*c)^2 ≤
      (a^2+A^2)*(b^2+B^2)*(c^2+C^2) + 2*((a*A)^2+(b*B)^2)*(c^2+C^2) := by
  linarith only [sq_nonneg ((a*b+A*B)*C - (a*B+A*b)*c),
    mul_nonneg (sq_nonneg (a*A-b*B)) (show 0 ≤ c^2+C^2 by positivity)]

theorem tri_average (a A b B c C : ℝ) :
    let S := a^2+A^2 + (b^2+B^2) + (c^2+C^2)
    let D := (a*A)^2 + (b*B)^2 + (c*C)^2
    let T := a*b*c + a*B*C + A*b*C + A*B*c
    3*T^2 ≤ 3*((a^2+A^2)*(b^2+B^2)*(c^2+C^2))+2*D*S := by
  dsimp only
  linarith only [tri_square a A b B c C, tri_square b B c C a A, tri_square c C a A b B,
    (show 0 ≤ (a*A)^2 * (a^2+A^2) by positivity),
    (show 0 ≤ (b*B)^2 * (b^2+B^2) by positivity),
    (show 0 ≤ (c*C)^2 * (c^2+C^2) by positivity)]

theorem tri_linear {T S D : ℝ} (hs : 0 ≤ S) (hd : 0 ≤ D) (hl : S ≤ 6)
    (hu : S ≤ 3+D) (ht : 27*T^2 ≤ S^3+18*D*S) :
    3*T ≤ S+4*D := by
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg S)
  have h₂ := mul_le_mul_of_nonneg_left hl (mul_nonneg hd hs)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  linarith only [ht,h₁,h₂,sq_nonneg D]

theorem tri_bound {a A b B c C : ℝ} (ha : a^2 ≤ 1) (hA : A^2 ≤ 1)
    (hb : b^2 ≤ 1) (hB : B^2 ≤ 1) (hc : c^2 ≤ 1) (hC : C^2 ≤ 1) :
    3*(a*b*c + a*B*C + A*b*C + A*B*c) ≤
      a^2+A^2 + (b^2+B^2) + (c^2+C^2) + 4*((a*A)^2 + (b*B)^2 + (c*C)^2) := by
  apply tri_linear (by positivity) (by positivity) (by linarith)
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hA),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hB),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hC)]
  have h := tri_average a A b B c C
  dsimp only at h
  linarith only [h, amgm (show 0 ≤ a^2+A^2 by positivity)
    (show 0 ≤ b^2+B^2 by positivity) (show 0 ≤ c^2+C^2 by positivity)]

theorem perm_four_real (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.permanent =
      A 0 0 * (A.submatrix (Fin.succAbove 0) Fin.succ).permanent +
      A 1 0 * (A.submatrix (Fin.succAbove 1) Fin.succ).permanent +
      A 2 0 * (A.submatrix (Fin.succAbove 2) Fin.succ).permanent +
      A 3 0 * (A.submatrix (Fin.succAbove 3) Fin.succ).permanent := by
  have hcast {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
      (V.permanent : ℂ) = (V.map Complex.ofReal).permanent := by
    simp [permanent, Complex.ofReal_sum, Complex.ofReal_prod]
  apply Complex.ofReal_injective
  rw [hcast, Five.perm_four]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, hcast, Matrix.map_apply]
  rfl

/-- Triangle products have even parity in the three pairs of opposite
edges, after naming the edges of one face a, b, c. -/
theorem matching_bound (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : M.IsSymm) (hu : ∀ i, M i i = 1) (he : ∀ i j, M i j ^ 2 ≤ 1) :
    3*M.permanent ≤
      (1+5*M 0 1^2)*(1+5*M 2 3^2) +
      (1+5*M 0 2^2)*(1+5*M 1 3^2) +
      (1+5*M 1 2^2)*(1+5*M 0 3^2) := by
  have ht := tri_bound (he 0 1) (he 2 3) (he 0 2) (he 1 3) (he 1 2) (he 0 3)
  rw [perm_four_real]
  simp only [perm_three_real, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [hu, hs.apply 0 1, hs.apply 0 2, hs.apply 0 3, hs.apply 1 2, hs.apply 1 3,
    hs.apply 2 3]
  linarith only [ht, sq_nonneg (M 0 1*M 2 3-M 0 2*M 1 3),
    sq_nonneg (M 0 1*M 2 3-M 1 2*M 0 3), sq_nonneg (M 0 2*M 1 3-M 1 2*M 0 3),
    sq_nonneg (M 0 1*M 2 3),sq_nonneg (M 0 2*M 1 3),sq_nonneg (M 1 2*M 0 3)]

end Four
end Lieb
