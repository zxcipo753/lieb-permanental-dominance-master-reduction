module

public import LiebMasterReductionLean.ShiftedTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Four
open scoped Matrix.Norms.L2Operator

variable {d b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem symm_edges (A : Pack 4 b) (hs : L.IsSymm) : (normalizedEdges A L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [normalizedEdges,of_apply,of_apply,ite_eq_right (Ne.symm h),ite_eq_right h,hs.apply i j,mul_comm]

theorem diagonal_zero (A : Pack 4 b) (L : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    normalizedEdges A L i i = 0 := ite_eq_left rfl

theorem normalize_price (hp : ∀ i, 0 < packetP A i)
    (hn : ∀ i j, 0 ≤ L i j) (hd : ∀ i, L i i ≤ packetP A i) :
    L.permanent ≤ (∏ i, packetP A i) * (1 + normalizedEdges A L).permanent := by
  let f i := Real.sqrt (packetP A i)
  let M := Matrix.of fun i j => f i * (1+normalizedEdges A L) i j * f j
  have he (i j) : L i j ≤ M i j := by
    have hx : 0 < f i := Real.sqrt_pos.mpr (hp i)
    have hy : 0 < f j := Real.sqrt_pos.mpr (hp j)
    change _ ≤ f i * (1+normalizedEdges A L) i j * f j
    rw [Matrix.add_apply]
    by_cases hij : i = j
    · subst j
      rw [one_apply_eq,diagonal_zero, add_zero,mul_one, ← sq,show f i ^ 2 = _ from Real.sq_sqrt (hp i).le]
      exact hd _
    rw [one_apply_ne hij,zero_add,normalizedEdges,of_apply,ite_eq_right hij,
      Real.sqrt_mul (hp i).le]
    change _ ≤ f i * (_/(f i*f j)) * f j
    exact le_of_eq (by field_simp)
  refine (perm_mono hn he).trans_eq ?_
  rw [scaled_perm f f (A:=M) (B:=1+normalizedEdges A L) (fun _ _ => rfl), ← sq, ← Finset.prod_pow]
  have hx (i) : f i ^ 2 = packetP A i := Real.sq_sqrt (hp i).le
  simp_rw [hx]

set_option maxHeartbeats 1700000 in
theorem operator_matching {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (hm : ‖M‖ ≤ 7/10) :
    3*(1+M).permanent ≤
      (1+4*M 0 1^2)*(1+4*M 2 3^2) +
      (1+4*M 0 2^2)*(1+4*M 1 3^2) +
      (1+4*M 1 2^2)*(1+4*M 0 3^2) := by
  have ht := triangle_operator hs hd hm
  rw [perm_four_real]
  simp only [perm_three_real, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Matrix.add_apply,one_apply,hd, hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
    hs.apply 1 2,hs.apply 1 3, hs.apply 2 3]
  linarith only [ht, sq_nonneg (M 0 1*M 2 3-M 0 2*M 1 3),
    sq_nonneg (M 0 1*M 2 3-M 1 2*M 0 3), sq_nonneg (M 0 2*M 1 3-M 1 2*M 0 3),
    sq_nonneg (M 0 1*M 2 3),sq_nonneg (M 0 2*M 1 3),sq_nonneg (M 1 2*M 0 3)]

end Four
end Lieb
