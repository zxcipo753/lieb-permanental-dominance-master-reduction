module

public import LiebMasterReductionLean.DuoRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem radius_nn (A : Pack 4 b) (k : Index b → ℝ) (x : Index b) :
    0 ≤ radius A k x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem row_sq (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (i : Fin b) :
    (discounted A k i i)^2 + Reveal.moving (discounted A k) i ^ 2 ≤
      1 + radius A k (i,0) * radius A k (i,1) := by
  refine (add_le_add (fixed_sq hp hu hk i) (outside_sq A k i)).trans ?_
  rw [radius_eq,radius_eq,swap_apply_left,swap_apply_right]
  linarith only [
    mul_nonneg (outside_nn A k i 0) (sq_nonneg (adjusted A k (i,1) (i,0))),
    mul_nonneg (outside_nn A k i 1) (sq_nonneg (adjusted A k (i,0) (i,1)))]

theorem row_product (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (i : Fin b) :
    (discounted A k i i)^2 + Reveal.moving (discounted A k) i ^ 2 ≤
      ∏ r : Fin 2, √(1+radius A k (i,r)^2) := by
  refine (row_sq hp hu hk i).trans ?_
  rw [Fin.prod_univ_two,← sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg (radius A k (i,0) - radius A k (i,1))]

theorem product (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) :
    (discounted A k).permanent ^ 2 ≤ ∏ x, √(1+radius A k x^2) := by
  have hh := discounted_nn A hk
  have hn : 0 ≤ (discounted A k).permanent := by
    rw [perm_rows]
    exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hh _ _
  refine (pow_le_pow_left₀ hn (Reveal.product_bound hh) 2).trans ?_
  rw [← Finset.prod_pow,Fintype.prod_prod_type]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [Real.sq_sqrt (by positivity)]
  exact row_product hp hu hk i

end Duo
end Lieb
