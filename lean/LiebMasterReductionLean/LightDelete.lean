module

public import LiebMasterReductionLean.LightCondition

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

variable {x : ℝ} {T : Matrix (Fin (b+1)) (Fin (b+1)) ℝ}

theorem face_cap (hc : Cap T x) (i : Fin (b+1)) : Cap (face T i) x :=
  fun _ _ => hc _ _

theorem face_light (hn : ∀ i j, 0 ≤ T i j) (hl : Light T) (i : Fin (b+1)) :
    Light (face T i) := by
  intro j
  rcases hl (i.succAbove j) with hs|hs
  · left
    rw [signal,Fin.sum_univ_succAbove _ i] at hs
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hs
  right
  rw [radius,Fin.sum_univ_succAbove _ i] at hs
  exact (le_add_of_nonneg_left (hn _ _)).trans hs

theorem positive (hn : ∀ i j, 0 ≤ M i j) : 0 ≤ (1+M).permanent := by
  rw [perm_rows]
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Minors.nonnegative hn _ _

theorem one_cost (hn : ∀ i j, 0 ≤ T i j) (hd : ∀ i, T i i = 0)
    (hl : Light T) (hc : Cap T x) (hx : 0 ≤ x) (i : Fin (b+1)) :
    (1+T).permanent ≤ (1+charge x)*(1+face T i).permanent := by
  have hs : radius T i ≤ max 0.3 (0.8*x) := by
    rcases hl i with h|h
    · exact le_max_of_le_right ((sum_cap hn hc i).trans (mul_le_mul_of_nonneg_right h hx))
    exact le_max_of_le_left h
  have hh : ∀ r, i ≠ r → ∑ k ∈ Finset.univ.erase i, T r k < 1 := by
    intro r _
    have h := radius_lt hn hl r
    rw [radius,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    exact (le_add_of_nonneg_left (hn _ _)).trans_lt h
  have he := Minors.cost hn hd i hh fun r _ => erased_cost hn hl hc hx r i
  have ht : (1+T).submatrix i.succAbove i.succAbove = 1+face T i := by
    ext r s
    simp only [face,Matrix.add_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Fin.succAbove_right_injective.eq_iff]
  rw [Minors.diagonal,ht] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (rate_nn hx))) (positive (fun _ _ => hn _ _)))

theorem two_cost {U : Matrix (Fin (b+2)) (Fin (b+2)) ℝ}
    (hn : ∀ i j, 0 ≤ U i j) (hd : ∀ i, U i i = 0)
    (hl : Light U) (hc : Cap U x) (hx : 0 ≤ x) (i : Fin (b+2)) (j : Fin (b+1)) :
    (1+U).permanent ≤ (1+charge x)^2 * (1+face (face U i) j).permanent := by
  rw [sq,mul_assoc]
  exact (one_cost hn hd hl hc hx i).trans (mul_le_mul_of_nonneg_left
    (one_cost (T:=face U i) (fun r s => hn (i.succAbove r) (i.succAbove s)) (fun r => hd (i.succAbove r)) (face_light hn hl i) (face_cap hc i)
      hx j) (add_nonneg zero_le_one (charge_nn hx)))

end SparseRow
end Lieb
