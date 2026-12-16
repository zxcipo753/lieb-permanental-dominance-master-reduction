module

public import LiebMasterReductionLean.DenseRows
public import LiebMasterReductionLean.FourCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Real

theorem light_triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : √a + √b ≤ 0.95) :
    12*a*b*c ≤ a^2+b^2+c^2 := by
  have hp := pow_le_pow_left₀ (by positivity) h 2
  have he : √a * √b ≤ 0.23 := by
    linarith only [hp, sq_nonneg (√a - √b)]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, sq_sqrt ha,sq_sqrt hb] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg ha hb),sq_nonneg (a-b),
    sq_nonneg (6*a*b-c),mul_nonneg ha hb]

variable {M : Matrix (Fin 4) (Fin 4) ℝ}

theorem light_vertex (h : (∑ i, rebate (signal M i)) < 0)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    signal M i ≤ 0.95 ∨ signal M j ≤ 0.95 ∨ signal M k ≤ 0.95 := by
  by_contra! hn
  let f l := rebate (signal M l) + 1/2
  have hh : ∑ l ∈ ({i,j,k} : Finset (Fin 4)), f l ≤ ∑ l, f l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro l _ _
    unfold f rebate
    split <;> norm_num
  rw [Finset.sum_insert (by simp [hij,hik]),Finset.sum_pair hjk] at hh
  have he : (∑ l, f l) = (∑ l, rebate (signal M l)) + 2 := by
    unfold f
    rw [Finset.sum_add_distrib]; norm_num
  rw [he] at hh
  simp only [f,rebate,ite_eq_left hn.1.le,ite_eq_left hn.2.1.le,ite_eq_left hn.2.2.le] at hh
  unfold rebate at h
  linarith

theorem two_entries {i j k : Fin 4} (h : signal M i ≤ 0.95) (hjk : j ≠ k) :
    √(M i j) + √(M i k) ≤ 0.95 := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun l => √(M i l))
    (Finset.subset_univ ({j,k} : Finset (Fin 4))) (fun l _ _ => sqrt_nonneg _)
  rw [Finset.sum_pair hjk] at hh
  exact hh.trans h

theorem triangle_bound (hs : M.IsSymm) (hn : ∀ i j, 0 ≤ M i j)
    (h : (∑ i, rebate (signal M i)) < 0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    12*M i j*M i k*M j k ≤ M i j^2+M i k^2+M j k^2 := by
  rcases light_vertex h hij hik hjk with hi|hj|hk
  · exact light_triangle (hn i j) (hn i k) (two_entries hi hjk)
  · have ht := light_triangle (c:=M i k) (hn j i) (hn j k) (two_entries hj hik)
    rw [hs.apply i j] at ht
    linarith only [ht]
  · have ht := light_triangle (c:=M i j) (hn k i) (hn k j) (two_entries hk hij)
    rw [hs.apply i k,hs.apply j k] at ht
    linarith only [ht]

set_option maxHeartbeats 1700000 in
theorem light_matching {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hs : M.IsSymm) (hd : ∀ i, M i i = 0) (hn : ∀ i j, 0 ≤ M i j)
    (h : (∑ i, rebate (signal M i)) < 0) :
    3*(1+M).permanent ≤
      (1+4*M 0 1^2)*(1+4*M 2 3^2) +
      (1+4*M 0 2^2)*(1+4*M 1 3^2) +
      (1+4*M 1 2^2)*(1+4*M 0 3^2) := by
  have h0 := triangle_bound hs hn h 0 1 2 (by decide) (by decide) (by decide)
  have h1 := triangle_bound hs hn h 0 1 3 (by decide) (by decide) (by decide)
  have h2 := triangle_bound hs hn h 0 2 3 (by decide) (by decide) (by decide)
  have h3 := triangle_bound hs hn h 1 2 3 (by decide) (by decide) (by decide)
  rw [Four.perm_four_real]
  simp only [perm_three_real, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Matrix.add_apply,one_apply,hd, hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
    hs.apply 1 2,hs.apply 1 3, hs.apply 2 3]
  linarith only [h0,h1,h2,h3, sq_nonneg (M 0 1*M 2 3-M 0 2*M 1 3),
    sq_nonneg (M 0 1*M 2 3-M 1 2*M 0 3), sq_nonneg (M 0 2*M 1 3-M 1 2*M 0 3),
    sq_nonneg (M 0 1*M 2 3),sq_nonneg (M 0 2*M 1 3),sq_nonneg (M 1 2*M 0 3)]

end Route
end Lieb
