module

public import LiebMasterReductionLean.DuoScaling

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem expansion (M : Table b) (i j : Fin b) :
    pack M i j = ∑ u : Perm (Fin 2), ∏ r, M (i,r) (j,u r) := by
  rw [pack,of_apply,perm_rows]
  rfl

theorem sum_bound (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) :
    (pack (scaled A k)).permanent ≤ exp (budget A / 2) * (discounted A k).permanent := by
  rw [perm_rows,perm_rows,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [expansion,discounted,of_apply]
  rw [Fintype.prod_sum,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Finset.prod_div_distrib,← Real.exp_sum,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sum_discountLog hp hu σ τ))
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => scaled_nn A hk _ _)

theorem of_discounted (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x)
    (h : (discounted A k).permanent ≤ exp (budget A / 2)) :
    (prices A pairAbs).permanent ≤ A.permanent.re := by
  rw [unsigned_formula hp hu hk,physical_formula hp hu]
  refine mul_le_mul_of_nonneg_left ((sum_bound hp hu hk).trans ?_)
    (Finset.prod_nonneg fun x _ => (p_pos hp hu x).le)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← exp_add,add_halves]

theorem moving_entry (A : Pack 4 b) (k : Index b → ℝ) {i j : Fin b} (h : j ≠ i) :
    discounted A k i j =
      adjusted A k (i,0) (j,0) * adjusted A k (i,1) (j,1) +
      adjusted A k (i,0) (j,1) * adjusted A k (i,1) (j,0) := by
  let M := Matrix.of (adjusted A k)
  have he : discounted A k i j = pack M i j := by
    rw [discounted,of_apply,expansion]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [M,adjusted,discountLog,h,Finset.prod_div_distrib,Real.exp_add]
  rw [he,pack,of_apply,perm_two]
  rfl

end Duo
end Lieb
