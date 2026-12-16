module

public import LiebMasterReductionLean.DuoEdge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem fixed_scalar {v t : ℝ} (ht : 0 ≤ t) (hv : 1+2*v^2 ≤ exp (6*t)) :
    ((1+v^2) / exp (3*t))^2 ≤ 1 + (v^2/exp (2*t))^2 := by
  rw [div_pow,div_pow,sq (exp (3*t)),← exp_add,show 3*t+3*t = 6*t by ring,
    sq (exp (2*t)),← exp_add,show (1+v^2)^2 = (1+2*v^2)+(v^2)^2 by ring,add_div]
  exact add_le_add ((div_le_one (exp_pos _)).mpr hv)
    (div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) (exp_le_exp.mpr (by linarith)))

theorem scaled_diag (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x : Index b) :
    scaled A k x x = 1 := by
  rw [scaled,of_apply,w_diag hp hu,div_self (hk x).ne',one_mul]

theorem fixed_entry (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (i : Fin b) :
    discounted A k i i =
      (1+w A (i,0) (i,1)^2)/exp (3*edgeLog A (i,0) (i,1)) := by
  simp only [discounted,of_apply,discountLog,↓reduceIte]
  rw [← Finset.sum_div,← expansion,pack,of_apply,perm_two]
  simp only [submatrix_apply,scaled_diag hp hu hk,one_mul,scaled_both hp hk]

theorem fixed_sq (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (i : Fin b) :
    (discounted A k i i)^2 ≤
      1 + adjusted A k (i,0) (i,1)^2 * adjusted A k (i,1) (i,0)^2 := by
  rw [fixed_entry hp hu hk,← mul_pow,adjusted_both hp hk]
  exact fixed_scalar (edge_nn hp hu _ _) (edge_gain hp hu (by simp))

end Duo
end Lieb
