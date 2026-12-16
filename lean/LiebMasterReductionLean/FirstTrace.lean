module

public import LiebMasterReductionLean.Component

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {n : ℕ} {D : Type} {A : Matrix D D ℂ}

def firstPrice (B C Y : Square (n+1)) : ℂ :=
  ((omitted B)ᵀ * C * (omitted Y)ᵀ * Cᴴ).trace

theorem first_trace (B C Y : Square (n+1)) :
    firstPrice B C Y = ∑ p, ∑ q, ∑ r, ∑ u,
      star (C p q) * (omitted B r p * omitted Y q u * C r u) := by
  simp only [firstPrice, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
    conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
  ring

theorem cut_with_first (hA : A.PosSemidef) (x y : Fin (n+1) → D) :
    mixed A x x * mixed A y y +
      firstPrice (A.submatrix x x) (A.submatrix x y) (A.submatrix y y) ≤
    mixed A (Sum.elim x y) (Sum.elim x y) := by
  have hm := exchange_psd hA x y
  let w := Function.update (crossVector A x y) (∅,∅) 0
  have hc := subform_bound hm w singleAxes singleAxes_injective (first_exchange_off A x y)
  have he (z : Fin (n+1) × Fin (n+1)) : w (singleAxes z) = A (x z.1) (y z.2) := by
    have hne : singleAxes z ≠ (∅,∅) := by simp [singleAxes]
    unfold w
    rw [Function.update_of_ne hne]
    exact single_minor A x y z.1 z.2
  rw [exchange_identity hA.isHermitian, peel_axis hm.isHermitian _ _ (no_exchange_off hA x y)]
  refine add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) hc)
  · simp [crossVector, exchangeKernel, minor_empty, minor_univ]
  · simp only [first_trace, dotProduct, mulVec, Pi.star_apply, Function.comp_apply, he,
      Fintype.sum_prod_type, Finset.mul_sum, submatrix_apply]
    simp only [singleAxes, exchangeKernel, of_apply, comp_minor]

theorem packets_with_first {A : Pack (n+1) 2} (hA : A.PosSemidef) :
    (block A 0 0).permanent * (block A 1 1).permanent +
      firstPrice (block A 0 0) (block A 0 1) (block A 1 1) ≤ A.permanent := by
  have h := cut_with_first hA (Prod.mk (0 : Fin 2)) (Prod.mk (1 : Fin 2))
  rw [mixed_eq, mixed_eq] at h
  exact h.trans (mixed_self A (twoLists _)).le

end Lieb
