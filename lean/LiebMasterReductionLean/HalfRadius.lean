module

public import LiebMasterReductionLean.BinaryGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace TwoEnds
open Real Route Discount SparseRow
variable {a b k : ℕ} {A : Pack a b} {M : Matrix (Fin b) (Fin b) ℝ}

def toll (p : ℝ) := p/(1+2*p)

theorem toll_square {p : ℝ} (hp : 0 ≤ p) : (1+toll p)^2 ≤ 1+2*p := by
  unfold toll
  field_simp
  linarith only [sq_nonneg p,pow_nonneg hp 3]

theorem local_bound {r m p : ℝ} (hp : 0 ≤ p) (hm : m ≤ p) (hr : m+r ≤ 1/2) :
    m+r*(2*toll p) ≤ 2*toll p := by
  unfold toll
  field_simp
  linarith only [hm,mul_le_mul_of_nonneg_right hr hp]

theorem subsum (hr : ∀ i, radius M i ≤ 1/2) (i j : Fin b) :
    M i j + (∑ u ∈ Finset.univ.erase j, M i u) ≤ 1/2 := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  exact hr i

variable {B : Matrix (Fin (b+1)) (Fin (b+1)) ℝ} {p : ℝ}

theorem minor (hn : ∀ i j, 0 ≤ B i j) (hd : ∀ i, B i i = 0)
    (hr : ∀ i, radius B i ≤ 1/2) (hp : 0 ≤ p) (hx : ∀ i j, B i j ≤ p) (i : Fin (b+1)) :
    (1+B).permanent ≤ (1+toll p)*(1+face B i).permanent := by
  have ht : ∀ j, i ≠ j → ∑ u ∈ Finset.univ.erase i, B j u < 1 := by
    intro j _
    linarith only [hn j i,subsum hr j i]
  have he := Minors.cost hn hd i ht fun j _ => local_bound hp (hx j i) (subsum hr j i)
  rw [Minors.diagonal] at he
  change _ ≤ _ * (face (1+B) i).permanent at he
  rw [normalized_face] at he
  have hm : 0 ≤ toll p := by unfold toll; positivity
  refine he.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (positive (M:=face B i) (fun _ _ => hn _ _)))
  change radius B i * (2*toll p) ≤ _
  linarith only [mul_le_mul_of_nonneg_right (hr i) hm]

theorem subrow (hn : ∀ i j, 0 ≤ B i j) (hr : ∀ i, radius B i ≤ 1/2)
    (i : Fin (b+1)) (j : Fin b) : radius (face B i) j ≤ 1/2 := by
  have h := hr (i.succAbove j)
  rw [radius,Fin.sum_univ_succAbove _ i] at h
  exact (le_add_of_nonneg_left (hn _ _)).trans h

end TwoEnds
end Lieb
