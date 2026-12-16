module

public import LiebMasterReductionLean.AxisMinor

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Axis
open Real Pairs
variable {d b : ℕ}

variable {A : Pack 2 b}

theorem first_pair (hp : A.PosSemidef) {i j : Fin b} (he : i ≠ j) :
    packetP A i * packetP A j + (firstPrice (block A i i) (block A i j) (block A j j)).re ≤
      packetValue A {i,j} := by
  rw [value_pair A he]
  have h := Complex.re_le_re (packets_with_first (pairBlock_psd hp i j))
  change ((block A i i).permanent * (block A j j).permanent +
    firstPrice (block A i i) (block A i j) (block A j j)).re ≤ _ at h
  rw [Complex.add_re,Complex.mul_re,← (Complex.nonneg_iff.mp
    (permanent_nonneg (block_psd hp i))).2,zero_mul,sub_zero] at h
  exact h

theorem list_factor (hp : A.PosSemidef) : ∃ d, ∃ X : Lists d 2 b, Xᴴ * X = A := by
  obtain ⟨Y,hY⟩ := gram_factor hp
  let e := (Fintype.equivFin (Fin b × Fin 2)).symm
  let X : Lists _ 2 b := Y.submatrix e id
  refine ⟨_,X,?_⟩
  rw [← hY]
  ext i j
  simp only [X,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact Equiv.sum_comp e (fun k => star (Y k i) * Y k j)

theorem one_endpoint (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {i j : Fin b} (he : i ≠ j) :
    packetP A i * packetP A j + (2 * weight (block A i j) ^ 2 + 2 * (max
      (weight (block A i j) - (1-‖block A i i 0 1‖)*√(2*packetP A j)) 0)^2) ≤
      packetValue A {i,j} := by
  refine le_trans (add_le_add le_rfl ?_) (first_pair hp he)
  obtain ⟨d,X,rfl⟩ := list_factor hp
  have hv (k : Fin b) (r : Fin 2) : ((packet X k)ᴴ * packet X k) r r = 1 := by
    rw [← packet_gram]
    exact hu _
  simp only [packetP,packet_gram]
  exact pair_axes _ _ (hv i) (hv j)

end Axis
end Lieb
