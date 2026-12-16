module

public import LiebMasterReductionLean.ScalePackets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

theorem maxPD_nonneg {n : ℕ} (C : Square n) : 0 ≤ maxPD C :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem fifth_max_price {A : Pack 5 b} (hA : A.PosSemidef) :
    (quinticPrice A).permanent ≤ (prices A maxPD).permanent := by
  apply perm_mono (price_nonneg hA)
  intro i j
  by_cases he : i = j
  · subst j
    rw [price_diagonal]
    exact (allowance_le_p hA i).trans (pd_diag hA i).ge
  exact (price_off A he).le

theorem three_edge {A : Pack 5 3} (hA : A.PosSemidef) (i j k : Fin 3)
    (hij : i ≠ j) (hd : Disjoint ({i,j} : Finset (Fin 3)) {k})
    (he : ({i,j} : Finset (Fin 3)) ∪ {k} = Finset.univ) :
    (packetP A i * packetP A j + 5 * maxPD (block A i j)^2) * packetP A k ≤ A.permanent.re := by
  have h := value_union hA hd
  rw [he, value_univ, value_single] at h
  exact (mul_le_mul_of_nonneg_right (five_gain hA hij) (packetP_nonneg hA _)).trans h

theorem three_triangle {A : Pack 5 b} (hA : A.PosSemidef) (i j k : Fin b) :
    2 * maxPD (block A i j) * maxPD (block A i k) * maxPD (block A j k) ≤
      maxPD (block A i j)^2 * packetP A k + maxPD (block A i k)^2 * packetP A j := by
  let x := maxPD (block A i j)
  let y := maxPD (block A i k)
  have hj := packetP_nonneg hA j
  have hk := packetP_nonneg hA k
  have ht := Real.le_sqrt_of_sq_le (pd_edge hA j k)
  rw [Real.sqrt_mul hj] at ht
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*x*y from
    mul_nonneg (mul_nonneg (by norm_num) (maxPD_nonneg _)) (maxPD_nonneg _))
  have hh := sq_nonneg (x*Real.sqrt (packetP A k) - y*Real.sqrt (packetP A j))
  rw [sub_sq, mul_pow, mul_pow y, Real.sq_sqrt hk, Real.sq_sqrt hj] at hh
  change 2*x*y*_ ≤ x^2*_ + y^2*_
  linarith only [h,hh]

theorem pd_symm {a : ℕ} {A : Pack a b} (hA : A.PosSemidef) (i j : Fin b) :
    maxPD (block A j i) = maxPD (block A i j) := by
  rw [block_adjoint hA, maxPD_adj]

theorem perm_three_real (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent = A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 1 0 * (A 0 1 * A 2 2 + A 0 2 * A 2 1) +
      A 2 0 * (A 0 1 * A 1 2 + A 0 2 * A 1 1) := by
  apply Complex.ofReal_injective
  have hcast : (A.permanent : ℂ) = (A.map Complex.ofReal).permanent := by
    simp [permanent, Complex.ofReal_sum, Complex.ofReal_prod]
  rw [hcast, perm_three]
  simp only [Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_mul]

/-- Average three single-edge cuts. The remaining three-cycle products
are absorbed by the Gram estimates on the opposite edges. -/
theorem maxPD_three {A : Pack 5 3} (hA : A.PosSemidef) :
    (prices A maxPD).permanent ≤ A.permanent.re := by
  have h₀ := three_edge hA 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := three_edge hA 0 2 1 (by decide) (by decide) (by decide)
  have h₂ := three_edge hA 1 2 0 (by decide) (by decide) (by decide)
  have ht := three_triangle hA 0 1 2
  have hu := three_triangle hA 1 0 2
  have hv := three_triangle hA 2 0 1
  rw [perm_three_real]
  simp only [prices, of_apply, pd_diag hA, pd_symm hA 0 1, pd_symm hA 0 2,
    pd_symm hA 1 2] at hu hv ⊢
  linarith only [h₀,h₁,h₂,ht,hu,hv]

theorem fifth_three {A : Pack 5 3} (hA : A.PosSemidef) :
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent :=
  fifth_complete_at hA ((cast_mono ((fifth_max_price hA).trans (maxPD_three hA))).trans
    (real_cast (permanent_nonneg hA)).le)

end Lieb
