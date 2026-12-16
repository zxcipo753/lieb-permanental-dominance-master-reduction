module

public import LiebMasterReductionLean.PairBalancedCost

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem minor_nonneg (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) :
    0 ≤ minorAxis A x := by
  have h := psd_edge (block_psd (A:=split A) (hp.submatrix _) (label x)) 0 1
  have hv (r) : block (split A) (label x) (label x) r r = 1 := hu _
  rw [hv,hv,Complex.one_re,one_mul] at h
  exact div_nonneg (sub_nonneg.mpr (le_of_sq_le_sq (h.trans_eq (one_pow 2).symm) zero_le_one))
    (sqrt_nonneg _)

theorem w_nn (A : Pack 4 b) (x y : Index b) : 0 ≤ w A x y :=
  div_nonneg (Pairs.weight_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem w_le (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) : w A x y ≤ 1 := by
  have hx := p_pos hp hu x
  have hy := p_pos hp hu y
  rw [w,← Real.sqrt_mul hx.le]
  apply (div_le_one (sqrt_pos.mpr (mul_pos hx hy))).mpr
  exact Real.le_sqrt_of_sq_le (Pairs.cross (A:=split A) (hp.submatrix _) _ _)

theorem D_upper (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) : D A x y ≤ 1 + 4*w A x y ^ 2 := by
  have h := le_min (minor_nonneg hp hu x) (minor_nonneg hp hu y)
  have hm := max_le (sub_le_self (w A x y) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h)) (w_nn A x y)
  unfold D
  linarith only [pow_le_pow_left₀ (le_max_right _ _) hm 2]

theorem first_cap (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) :
    D A x y ≤ 5 := by
  refine (D_upper hp hu x y).trans ?_
  linarith only [pow_le_pow_left₀ (w_nn A x y) (w_le hp hu x y) 2]

end Duo
end Lieb
