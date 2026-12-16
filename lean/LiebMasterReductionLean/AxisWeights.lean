module

public import LiebMasterReductionLean.AxisNormalization

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem D_ge (A : Pack 4 b) (x y : Index b) : 1 + 2*w A x y^2 ≤ D A x y :=
  le_add_of_nonneg_right (by positivity)

theorem D_pos (A : Pack 4 b) (x y : Index b) : 0 < D A x y :=
  lt_of_lt_of_le (by positivity) (D_ge A x y)

theorem psi_nn (A : Pack 4 b) (x y : Index b) : 0 ≤ psi A x y := by
  have h := D_pos A x y
  unfold psi
  split <;> positivity

theorem psi_symm (hp : A.PosSemidef) (x y : Index b) : psi A y x = psi A x y := by
  simp only [psi,D,eq_comm (a:=y) (b:=x),w_symm hp x y,min_comm (minorAxis A y)]

theorem discount_le (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {x y : Index b} (hne : x ≠ y) :
    D A x y ^ (1/3:ℝ) ≤ exp (edgeLog A x y) ^ 2 := by
  refine (Real.rpow_le_rpow (D_pos A x y).le (D_le hp hu hne)
    (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
  rw [← Real.exp_mul,sq,← Real.exp_add]
  congr 1
  ring

def q (A : Pack 4 b) (k : Index b → ℝ) (x : Index b) := ∑ y, psi A x y * (k y / k x)

theorem comparison (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x : Index b) :
    radius A (fun y => √(k y)) x ≤ q A k x := by
  rw [q,← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    show psi A x x = 0 by simp [psi],zero_mul,add_zero]
  refine Finset.sum_le_sum fun y hy => ?_
  have he : x ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
  rw [adjusted,scaled,of_apply,div_pow,mul_pow,div_pow,Real.sq_sqrt (hk y).le,
    Real.sq_sqrt (hk x).le,psi,ite_eq_right he,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
    (Real.rpow_pos_of_pos (D_pos _ _ _) _) (discount_le hp hu he)) (div_pos (hk y) (hk x)).le

end Duo
end Lieb
