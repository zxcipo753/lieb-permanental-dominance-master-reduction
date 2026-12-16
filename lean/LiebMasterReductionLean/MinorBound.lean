module

public import LiebMasterReductionLean.MinorStep

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Minors
open Real
variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}

theorem maximum (hn : ∀ i j, 0 ≤ M i j) (hd : ∀ i, M i i = 0)
    {m : ℝ} {i j : I} (hij : i ≠ j)
    (hr : ∀ r, i ≠ r → ∑ k ∈ Finset.univ.erase i, M r k < 1)
    (hm : ∀ r, i ≠ r → M r i + (∑ k ∈ Finset.univ.erase i, M r k)*m ≤ m) :
    cofactor (1+M) i j ≤ m * cofactor (1+M) i i := by
  have hj := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩
  obtain ⟨r,hr',hmax⟩ := Finset.exists_max_image _ (cofactor (1+M) i) ⟨j,hj⟩
  have h := Ne.symm (Finset.mem_erase.mp hr').1
  refine (hmax _ hj).trans ?_
  have ht := step hn hd h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
  have he := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hn r k)
  rw [← Finset.sum_mul] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hr r h))
  linarith only [ht,he,mul_le_mul_of_nonneg_right (hm r h) (nonneg (nonnegative hn) i i)]

theorem cost (hn : ∀ i j, 0 ≤ M i j) (hd : ∀ i, M i i = 0) {m : ℝ} (i : I)
    (hr : ∀ r, i ≠ r → ∑ k ∈ Finset.univ.erase i, M r k < 1)
    (hm : ∀ r, i ≠ r → M r i + (∑ k ∈ Finset.univ.erase i, M r k)*m ≤ m) :
    (1+M).permanent ≤ (1+(∑ k, M i k)*m)*cofactor (1+M) i i := by
  rw [expansion _ i,add_mul,one_mul,mul_assoc,Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : i = j
  · subst j; simp [hd]
  exact mul_le_mul_of_nonneg_left (maximum hn hd h hr hm) (hn _ _)

end Minors
end Lieb
