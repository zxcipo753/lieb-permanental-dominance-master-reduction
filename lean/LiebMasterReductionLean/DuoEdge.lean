module

public import LiebMasterReductionLean.DuoSum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem edge_symm (A : Pack 4 b) (x y : Index b) : edgeLog A y x = edgeLog A x y := by
  rw [edgeLog,edgeLog,Finset.pair_comm]

theorem edge_nn (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) : 0 ≤ edgeLog A x y :=
  div_nonneg (valueLog_nonneg (hp.submatrix _) (pos_all hp hu) _) (by norm_num)

theorem edge_value (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {x y : Index b} (hne : x ≠ y) :
    exp (6 * edgeLog A x y) = packetValue (split A) {label x,label y} / (p A x * p A y) := by
  rw [edgeLog,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0),valueLog,
    Finset.sum_pair (label.injective.ne hne),exp_sub,exp_add,
    exp_log (value_positive (A:=split A) (hp.submatrix _) (pos_all hp hu) _),
    exp_log (pos_all hp hu _),exp_log (pos_all hp hu _)]
  rfl

theorem edge_gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {x y : Index b} (hne : x ≠ y) :
    1 + 2 * (w A x y)^2 ≤ exp (6 * edgeLog A x y) := by
  have hx := p_pos hp hu x
  have hy := p_pos hp hu y
  rw [edge_value hp hu hne,w,div_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,
    ← mul_div_assoc,add_div' _ _ _ (mul_pos hx hy).ne',one_mul]
  exact div_le_div_of_nonneg_right
    (Pairs.matching_edge (A:=split A) (hp.submatrix _) (label.injective.ne hne)) (mul_pos hx hy).le

theorem scaled_both (hp : A.PosSemidef)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x y : Index b) :
    scaled A k x y * scaled A k y x = w A x y ^ 2 := by
  have hx := hk x
  have hy := hk y
  rw [scaled,of_apply,of_apply,w_symm hp x y]
  field_simp

theorem adjusted_both (hp : A.PosSemidef)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x y : Index b) :
    adjusted A k x y * adjusted A k y x = w A x y ^ 2 / exp (2 * edgeLog A x y) := by
  rw [adjusted,adjusted,div_mul_div_comm,scaled_both hp hk,edge_symm A x y,two_mul,exp_add]

end Duo
end Lieb
