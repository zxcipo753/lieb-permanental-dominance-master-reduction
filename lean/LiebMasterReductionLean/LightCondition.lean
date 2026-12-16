module

public import LiebMasterReductionLean.PairCharge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

def Light (M : Matrix (Fin b) (Fin b) ℝ) :=
  ∀ i, signal M i ≤ 0.8 ∨ radius M i ≤ 0.3

def Cap (M : Matrix (Fin b) (Fin b) ℝ) (x : ℝ) := ∀ i j, √(M i j) ≤ x

variable {x : ℝ}

theorem sum_cap (hn : ∀ i j, 0 ≤ M i j) (hc : Cap M x) (i : Fin b) :
    radius M i ≤ signal M i * x := by
  rw [signal,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (Real.mul_self_sqrt (hn i j)).symm.le.trans
    (mul_le_mul_of_nonneg_left (hc i j) (sqrt_nonneg _))

theorem erase_sq (hn : ∀ i j, 0 ≤ M i j) {i : Fin b} (hs : signal M i ≤ 0.8) (j : Fin b) :
    (∑ k ∈ Finset.univ.erase j, M i k) ≤ (0.8-√(M i j))^2 := by
  have ht := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ.erase j)
    (f:=fun k => √(M i k)) (fun _ _ => sqrt_nonneg _)
  simp_rw [Real.sq_sqrt (hn i _)] at ht
  rw [signal,← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact ht.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)
    (by linarith only [hs]) 2)

theorem radius_lt (hn : ∀ i j, 0 ≤ M i j) (hl : Light M) (i : Fin b) :
    radius M i < 1 := by
  rcases hl i with hs|hs
  · have ht := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ)
      (f:=fun k => √(M i k)) (fun _ _ => sqrt_nonneg _)
    simp_rw [Real.sq_sqrt (hn i _)] at ht
    exact (ht.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)
      hs 2)).trans_lt (by norm_num)
  exact hs.trans_lt (by norm_num)

theorem erased_cost (hn : ∀ i j, 0 ≤ M i j) (hl : Light M) (hc : Cap M x) (hx : 0 ≤ x)
    (i j : Fin b) :
    M i j + (∑ k ∈ Finset.univ.erase j, M i k)*rate x ≤ rate x := by
  have hh : (√(M i j))^2 + (∑ k ∈ Finset.univ.erase j, M i k) = radius M i := by
    rw [Real.sq_sqrt (hn _ _),Finset.add_sum_erase _ _ (Finset.mem_univ _),radius]
  conv_lhs => arg 1; rw [← Real.sq_sqrt (hn i j)]
  rcases hl i with hs|hs
  · refine rate_sqrt hx (sqrt_nonneg _) (hc i j) ?_
      (hh.le.trans ((sum_cap hn hc i).trans (mul_le_mul_of_nonneg_right hs hx))) (erase_sq hn hs j)
    exact (Finset.single_le_sum (f:=fun k => √(M i k))
      (fun _ _ => sqrt_nonneg _) (Finset.mem_univ _)).trans hs
  exact rate_low hx (sqrt_nonneg _) (hc i j) (hh.le.trans hs)

end SparseRow
end Lieb
