module

public import LiebMasterReductionLean.MinorRates

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

theorem charge_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1+charge x)^2 ≤ max ((1+0.46*x^2)^2) (1+4*(x^2)^2) := by
  by_cases hh : x ≤ 0.5
  · refine le_max_of_le_left (pow_le_pow_left₀ (add_nonneg zero_le_one (charge_nn hx))
      (add_le_add le_rfl ?_) 2)
    unfold charge rate
    split
    next h =>
      rw [max_eq_left (by linarith only [h] : 0.8*x ≤ 0.3)]
      linarith only [sq_nonneg x]
    next h =>
      rw [max_eq_right (by linarith only [h] : 0.3 ≤ 0.8*x),
        max_eq_left (by nlinarith : 1.1*x^2 ≤ 0.55*x)]
      linarith only [sq_nonneg x]
  refine le_max_of_le_right ?_
  have hc : charge x = 0.88*x^3 := by
    unfold charge rate
    rw [ite_eq_right (by linarith : ¬ x ≤ 0.375),
      max_eq_right (by linarith only [hh] : 0.3 ≤ 0.8*x),
      max_eq_right (by nlinarith : 0.55*x ≤ 1.1*x^2)]
    ring
  have ht : x^3 ≤ 0.125+3*(x-0.5) := by
    linarith only [mul_nonneg (show 0 ≤ x-0.5 by linarith)
      (show 0 ≤ 3-(x^2+x*0.5+0.25) by nlinarith)]
  have he : 0 ≤ 4*x-(2*0.88+0.88^2*x^3) := by linarith only [hh,ht]
  rw [hc]
  linarith only [mul_nonneg (pow_nonneg hx 3) he]

theorem paid {A : Pack 4 b} (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {i j : Fin b} (h : i ≠ j) :
    (table A i i * table A j j) * (1+charge (√(edges (table A) i j)))^2 ≤
      packetValue A {i,j} := by
  have ht := table_data hp hu
  have he := edges_nn ht.nn i j
  have hx := mul_pos (pos ht i) (pos ht j)
  have hm := charge_bound (sqrt_nonneg _) (Real.sqrt_le_one.mpr (edge_le ht i j))
  rw [Real.sq_sqrt he] at hm
  refine (mul_le_mul_of_nonneg_left hm hx.le).trans ?_
  rw [mul_max_of_nonneg _ _ hx.le]
  refine max_le ?_ ?_
  · rw [← Real.sq_sqrt hx.le,← mul_pow,mul_add,mul_one,edges,of_apply,ite_eq_right h,
      mul_left_comm _ (0.46:ℝ),mul_div_cancel₀ _ (sqrt_pos.mpr hx).ne']
    exact linear_gain hp hu h
  obtain ⟨d,X,rfl⟩ := Quartet.gram_lists hp
  rw [← Finset.prod_pair (f:=fun k => table (Xᴴ * X) k k) h]
  refine Discount.match_one ht ht.nn (table_le hp hu) ?_ i j h
  intro p q h
  rw [off _ h]
  exact Pairs.reciprocal_quartet X _ _

end SparseRow
end Lieb
