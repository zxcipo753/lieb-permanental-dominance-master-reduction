module

public import LiebMasterReductionLean.DuoDiscount

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def weight (A : Pack 4 b) : Table b :=
  Matrix.of fun x y => Pairs.weight (block (split A) (label x) (label y))

def w (A : Pack 4 b) (x y : Index b) := weight A x y / (√(p A x) * √(p A y))

def scaled (A : Pack 4 b) (k : Index b → ℝ) : Table b :=
  Matrix.of fun x y => w A x y * (k y / k x)

def pack (M : Table b) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j => (M.submatrix (Prod.mk i) (Prod.mk j)).permanent

def discounted (A : Pack 4 b) (k : Index b → ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j => ∑ u : Perm (Fin 2),
    (∏ r, scaled A k (i,r) (j,u r)) / exp (discountLog A i j u)

def adjusted (A : Pack 4 b) (k : Index b → ℝ) (x y : Index b) :=
  scaled A k x y / exp (edgeLog A x y)

theorem split_apply (A : Pack 4 b) (i j : Fin b) (r s : Fin 2) :
    block (split A) (label (i,r)) (label (j,s)) =
      block (paired (block A i j)) r s := by
  ext x y
  simp [block,split,splitEquiv,paired]

theorem pack_weight (A : Pack 4 b) : pack (weight A) = prices A pairAbs := by
  ext i j
  rw [prices,of_apply,pair_unsigned,pack,of_apply]
  congr 1
  ext r s
  rw [weight,submatrix_apply,of_apply,split_apply]
  rfl

theorem weight_symm (hp : A.PosSemidef) (x y : Index b) :
    weight A y x = weight A x y := by
  rw [weight,of_apply,of_apply,block_adjoint (A:=split A) (hp.submatrix _) _ _,Pairs.weight_adj]

theorem w_symm (hp : A.PosSemidef) (x y : Index b) : w A y x = w A x y := by
  rw [w,w,weight_symm hp x y,mul_comm]

theorem w_diag (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) : w A x x = 1 := by
  have h := p_pos hp hu x
  have he : weight A x x = p A x := Pairs.weight_diag (block_psd (A:=split A) (hp.submatrix _) _)
  rw [w,he,Real.mul_self_sqrt h.le,div_self h.ne']

theorem scaled_nn (A : Pack 4 b) {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x y : Index b) :
    0 ≤ scaled A k x y :=
  mul_nonneg (div_nonneg (Pairs.weight_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
    (div_pos (hk _) (hk _)).le

theorem adjusted_nn (A : Pack 4 b) {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (x y : Index b) : 0 ≤ adjusted A k x y :=
  div_nonneg (scaled_nn A hk x y) (exp_pos _).le

theorem discounted_nn (A : Pack 4 b) {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (i j : Fin b) : 0 ≤ discounted A k i j :=
  by
    rw [discounted,of_apply]
    exact Finset.sum_nonneg fun _ _ => div_nonneg
      (Finset.prod_nonneg fun _ _ => scaled_nn A hk _ _) (exp_pos _).le

end Duo
end Lieb
